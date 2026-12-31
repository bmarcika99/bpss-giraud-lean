import QHD.StacksBridge.ResolutionChartExistence
import QHD.Numerical.FundamentalCycle
import QHD.StacksBridge.AutomaticSNC
import QHD.StacksBridge.ChartDifferentials
import QHD.StacksBridge.PowerDivisor
import QHD.StacksBridge.DivisorialAtlas
import QHD.Lattice.FinalWeights
import QHD.Lattice.RealizedTree

/-! # The rational power and parameter atlas on an ABC resolution

This module joins existing resolution and divisor constructions.  It does
not assume a `PowerData`, `PowerDivisor`, or `ParameterAtlas`: these are
constructed from the actual tangent-chart presentation.  The full
exceptional-divisor wrapper obtains that presentation from the projective
resolution and obtains rationality from an explicit Laufer computation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Lattice
open QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    [Algebra K A] [Algebra.EssFiniteType K A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine (algebraMap K A) f} {V : Cover X}
    [IsLocalRing A] [IsNoetherianRing A]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- From the actual two-chart resolution data, construct the rational
pluricanonical divisor and the centered parameter atlas used by v16.
The rationality input is converted to the required `H¹(O_X)=0` statement
using the existing resolution comparison.
-/
theorem exists_power_atlas_of_ABC_resolution
    [Infinite K] [IsProper f]
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts Y E M V)
    (nodes : TwoNodes M) (rat : M.RationalNumerical) :
    letI : IsIntegral X := resolution_integral_cartier b R r D.divisors
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
    letI : Algebra K X.functionField :=
      CodimOne.fieldAlgebra (algebraMap K A) f
    letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
        D.cotangent_rank_two r
    ∃ d : QHD.Log.PowerData K X.functionField M,
      ∃ B : QHD.Log.ParameterAtlas d,
        CodimOne.PowerDivisor D
          (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) d ∧
        CodimOne.Centered D
          (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B := by
  letI : IsIntegral X := resolution_integral_cartier b R r D.divisors
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : Algebra K X.functionField :=
    CodimOne.fieldAlgebra (algebraMap K A) f
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    D.cotangent_rank_two r
  let i₀ : ι := Classical.choose nodes
  let neg : ∀ i, M.entry i i ≤ -2 := (abc_diagonal_bounds b R).1
  have snc : D.transverse :=
    OpenCech.Crossings.transverse D i₀ neg (b.realized_tree R).isAcyclic R.simple
  have rationalH1 : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)) :=
    (resolution_rational_iff_cartier r D.divisors).mp rat
  let h : CodimOne.Coefficients (algebraMap K A) f :=
    CodimOne.fieldAlgebra_coefficients (algebraMap K A) f
  obtain ⟨d, divisor, _⟩ :=
    OpenCech.Pluri.exists_divisor (D := D) snc r rationalH1 i₀ neg h 0
  obtain ⟨B, centered⟩ := OpenCech.CodimOne.atlas D h snc divisor
  exact ⟨d, B, divisor, centered⟩

/-- Start with the actual full exceptional divisor of a projective ABC
resolution.  The chart presentation is obtained from
`exists_resolution_charts_of_full_exceptional_divisor`; the numerical
rationality certificate is the explicit Laufer computation ending at
`-2`.  The power and parameter atlas are then constructed by the theorem
above.
-/
theorem exists_power_atlas_of_full_exceptional_divisor
    [Infinite K]
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (C : ι → EmbeddedLine (algebraMap K A) f)
    (H : FullExceptionalDivisor C M)
    (nodes : TwoNodes M) (lauferStart : ι) (steps : List ι)
    (test : M.runLaufer (basisCycle lauferStart) steps = some (-2)) :
    ∃ (C' : ι → EmbeddedLine (algebraMap K A) f) (V : Cover X)
      (D : TangentCharts C' (lineIdeals C) M V),
      letI : IsProper f := isProper_of_isProjectiveMorphism f proj
      letI : IsIntegral X :=
        resolution_integral_cartier b R (H.family proj iso) D.divisors
      letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
      letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
      letI : Algebra K X.functionField :=
        CodimOne.fieldAlgebra (algebraMap K A) f
      letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
        (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
          D.cotangent_rank_two (H.family proj iso)
      ∃ d : QHD.Log.PowerData K X.functionField M,
        ∃ B : QHD.Log.ParameterAtlas d,
          CodimOne.PowerDivisor D
            (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) d ∧
          CodimOne.Centered D
            (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  let hc : M.CutConnected := M.cutConnected_of_connected (b.realized_connected R)
  have rat : M.RationalNumerical := (M.rational_iff_runLaufer hc test).2 rfl
  obtain ⟨C', V, hD⟩ :=
    exists_resolution_charts_of_full_exceptional_divisor b R proj iso H rat
  let D : TangentCharts C' (lineIdeals C) M V := Classical.choice hD
  letI : IsIntegral X :=
    resolution_integral_cartier b R (H.family proj iso) D.divisors
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : Algebra K X.functionField :=
    CodimOne.fieldAlgebra (algebraMap K A) f
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    D.cotangent_rank_two (H.family proj iso)
  refine ⟨C', V, D, ?_⟩
  exact exists_power_atlas_of_ABC_resolution b R (H.family proj iso) D nodes rat

end QHD.StacksBridge
