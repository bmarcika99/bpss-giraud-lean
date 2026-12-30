import QHD.StacksBridge.ResolutionChartExistence
import QHD.StacksBridge.AutomaticSNC
import QHD.StacksBridge.ChartDifferentials
import QHD.StacksBridge.PowerDivisor
import QHD.StacksBridge.DivisorialAtlas
import QHD.Lattice.FinalWeights
import QHD.Lattice.RealizedTree
import QHD.GoodCharacteristic.GraphCertificate

/-! # Construct the power atlas in good characteristic

The two-chart geometry, rank-two cotangent basis, corrected canonical
power, global generator and codimension-one atlas are constructed from
the resolution, not supplied as additional hypotheses. The only new
field assumptions are a graph-bounded supply of scalars, invertibility of
2, and invertibility of the denominator-clearing power. The old infinite-
field interfaces remain as compatibility wrappers.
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
    {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine (algebraMap K A) f} {V : Cover X}
    [IsLocalRing A] [IsNoetherianRing A]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

section InvertibleTwo

variable [NeZero (2 : K)]

theorem exists_power_atlas_of_ABC_resolution_of_enoughScalars
    [IsProper f]
    (hK : QHD.GoodCharacteristic.EnoughScalars K M.chartCardinalityBound)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts Y E M V)
    (nodes : TwoNodes M) (rat : M.RationalNumerical) (extra : ℕ)
    (hp : (M.logPower extra : K) ≠ 0) :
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
          (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B ∧ d.extra = extra := by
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
  obtain ⟨d, divisor, he⟩ :=
    OpenCech.Pluri.exists_divisor_of_enoughScalars (D := D)
      (hK.mono M.card_le_chartCardinalityBound) snc r rationalH1 i₀ neg h extra
      (QHD.Log.power_ne_zero_of_base (M := M) extra hp)
  obtain ⟨B, centered⟩ := OpenCech.CodimOne.atlas D h snc divisor
  exact ⟨d, B, divisor, centered, he⟩

theorem exists_power_atlas_of_ABC_resolution_goodCharacteristic
    [Infinite K] [IsProper f]
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts Y E M V)
    (nodes : TwoNodes M) (rat : M.RationalNumerical) (extra : ℕ)
    (hp : (M.logPower extra : K) ≠ 0) :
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
          (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B ∧ d.extra = extra := by
  exact exists_power_atlas_of_ABC_resolution_of_enoughScalars
    (QHD.GoodCharacteristic.enoughScalars_of_infinite _) b R r D nodes rat extra hp


/-- Construct the atlas from the same rationality and full-exceptional-
divisor hypotheses as the public BPSS bound. -/
theorem exists_power_atlas_of_full_exceptional_divisor_of_enoughScalars
    (hK : QHD.GoodCharacteristic.EnoughScalars K M.chartCardinalityBound)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (C : ι → EmbeddedLine (algebraMap K A) f)
    (H : FullExceptionalDivisor C M)
    (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)))
    (extra : ℕ) (hp : (M.logPower extra : K) ≠ 0) :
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
            (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B ∧ d.extra = extra := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  have rat : M.RationalNumerical :=
    (resolution_rational_iff_cartier (H.family proj iso) H.configuration).mpr rational
  obtain ⟨C', V, hD⟩ :=
    exists_resolution_charts_of_full_exceptional_divisor_of_enoughScalars hK b R proj iso H rat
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
  exact exists_power_atlas_of_ABC_resolution_of_enoughScalars hK b R (H.family proj iso) D nodes rat extra hp

theorem exists_power_atlas_of_full_exceptional_divisor_goodCharacteristic
    [Infinite K]
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (C : ι → EmbeddedLine (algebraMap K A) f)
    (H : FullExceptionalDivisor C M)
    (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)))
    (extra : ℕ) (hp : (M.logPower extra : K) ≠ 0) :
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
            (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B ∧ d.extra = extra := by
  exact exists_power_atlas_of_full_exceptional_divisor_of_enoughScalars
    (QHD.GoodCharacteristic.enoughScalars_of_infinite _) b R proj iso C H nodes rational extra hp

end InvertibleTwo

/-- Use the finite graph certificate directly: both required field
invertibility conditions follow from a single nonzero integer. -/
theorem exists_power_atlas_of_geometricBadInteger_of_enoughScalars
    (hK : QHD.GoodCharacteristic.EnoughScalars K M.chartCardinalityBound)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (C : ι → EmbeddedLine (algebraMap K A) f)
    (H : FullExceptionalDivisor C M)
    (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)))
    (extra : ℕ) (W T : ICycle ι) (q : ℤ)
    (hbad : (M.geometricBadInteger extra W T q : K) ≠ 0) :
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
            (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B ∧ d.extra = extra := by
  letI : NeZero (2 : K) := ⟨(M.geometricBadInteger_factors extra W T q hbad).1⟩
  exact exists_power_atlas_of_full_exceptional_divisor_of_enoughScalars
    hK b R proj iso C H nodes rational extra
    (M.logPower_ne_zero_of_geometricBadInteger extra W T q hbad)

theorem exists_power_atlas_of_geometricBadInteger
    [Infinite K]
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (C : ι → EmbeddedLine (algebraMap K A) f)
    (H : FullExceptionalDivisor C M)
    (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)))
    (extra : ℕ) (W T : ICycle ι) (q : ℤ)
    (hbad : (M.geometricBadInteger extra W T q : K) ≠ 0) :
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
            (CodimOne.fieldAlgebra_coefficients (algebraMap K A) f) B ∧ d.extra = extra := by
  exact exists_power_atlas_of_geometricBadInteger_of_enoughScalars
    (QHD.GoodCharacteristic.enoughScalars_of_infinite _) b R proj iso C H nodes rational extra W T q hbad

end QHD.StacksBridge
