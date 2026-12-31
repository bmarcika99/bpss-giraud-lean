import QHD.CartierTraceFamily
import QHD.StacksBridge.ABCPowerAtlas
import QHD.StacksBridge.DivisorialCover
import QHD.StacksBridge.ResolutionNormality
import QHD.LineFrameFamily
import QHD.SheafResolution
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-! # Construct the canonical Giraud geometry on an ABC resolution

The numerical power atlas is followed by the established scalar,
differential, normal, line, crossing, and component constructors.  No
component twists, normal sequences, rational frames, or forest marks are
accepted as extra input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v w

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice
open QHD.StacksBridge.OpenCech
open QHD.StacksBridge.OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

section FrameCanonical

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

namespace LineFrameGeometry

variable {D : OpenCech.TangentCharts C E M V}
    (G : LineFrameGeometry D H)

/-- The existing differential-to-adjunction chain constructs every field
of `CanonicalGeometry`.  The only inputs are the line-frame geometry and
the ABC graph realization; component twists, component sequences, the
Čech pair, and forest normalization are all derived downstream. -/
def canonical (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
    letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
      Tangent.coherent (resolutionOver (algebraMap K A) f)
    letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
      _root_.isQuasicoherent_of_isCoherent _
    letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
    letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
    letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
    letI : (D.ambient.equations G.snc).presentation.logSheaf.IsCoherent :=
      (D.ambient.equations G.snc).log_coherent
    letI : (D.divisors.logLine
      (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))).IsCoherent :=
        D.divisors.logLine_coherent (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))
    CanonicalGeometry (algebraMap K A) f E M (structureModule X)
      (D.ambient.equations G.snc).presentation.logSheaf
      (D.divisors.logLine (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))) H := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
    Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  let N := D.ambient.equations G.snc
  letI : N.presentation.logSheaf.IsCoherent := N.log_coherent
  let invK := Tangent.canonical_inv (resolutionOver (algebraMap K A) f)
  letI : (D.divisors.logLine invK).IsCoherent := D.divisors.logLine_coherent invK
  let normal : NormalAdjunction D.ambient G.snc H :=
    Classical.choice G.toDifferential.adjunction
  exact ((normal.lines.axis.crossing b R).adjunction b R).components.parameters.canonical b R

end LineFrameGeometry

end FrameCanonical

section ABCResolution

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- Construct the complete canonical Giraud input from the actual full
exceptional divisor of an ABC resolution.  The rational power, centered
parameter atlas, scalar cover, differential frames, and all downstream
component and forest data are constructed, not assumed. -/
theorem exists_canonical_geometry_of_full_exceptional_divisor
    [Infinite K] [Algebra K A] [Algebra.EssFiniteType K A]
    [IsLocalRing A] [IsNoetherianRing A]
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (C : ι → EmbeddedLine (algebraMap K A) f)
    (H₀ : FullExceptionalDivisor C M)
    (nodes : TwoNodes M) (lauferStart : ι) (steps : List ι)
    (test : M.runLaufer (basisCycle lauferStart) steps = some (-2)) :
    ∃ (C' : ι → EmbeddedLine (algebraMap K A) f) (V' : OpenCech.Cover X)
      (D : OpenCech.TangentCharts C' (lineIdeals C) M V'),
      letI : IsProper f := isProper_of_isProjectiveMorphism f proj
      letI : IsIntegral X :=
        resolution_integral_cartier b R (H₀.family proj iso) D.divisors
      letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
      letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
      letI : Algebra K X.functionField := fieldAlgebra (algebraMap K A) f
      letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
        (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
          D.cotangent_rank_two (H₀.family proj iso)
      letI : Algebra K Γ(X,V'.U) := sectionAlgebra (algebraMap K A) f V'.U
      letI : Algebra K Γ(X,V'.V) := sectionAlgebra (algebraMap K A) f V'.V
      letI : Algebra K Γ(X,V'.over) := sectionAlgebra (algebraMap K A) f V'.over
      let snc : D.transverse :=
        Crossings.transverse D (Classical.choose nodes) (abc_diagonal_bounds b R).1
          (b.realized_tree R).isAcyclic R.simple
      letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
        Tangent.coherent (resolutionOver (algebraMap K A) f)
      letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
        _root_.isQuasicoherent_of_isCoherent _
      let S : X.Modules := (D.ambient.equations snc).presentation.logSheaf
      let L : X.Modules :=
        D.divisors.logLine (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))
      letI : S.IsCoherent := (D.ambient.equations snc).log_coherent
      letI : L.IsCoherent := D.divisors.logLine_coherent
        (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))
      Nonempty (CanonicalGeometry (algebraMap K A) f (lineIdeals C) M
        (structureModule X) S L X.functionField) := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  let r : ExceptionalFamily f (lineIdeals C) := H₀.family proj iso
  let hc : M.CutConnected := M.cutConnected_of_connected (b.realized_connected R)
  let rat : M.RationalNumerical := (M.rational_iff_runLaufer hc test).mpr rfl
  obtain ⟨C', V', hD⟩ :=
    exists_resolution_charts_of_full_exceptional_divisor b R proj iso H₀ rat
  let D : OpenCech.TangentCharts C' (lineIdeals C) M V' := Classical.choice hD
  letI : IsIntegral X := resolution_integral_cartier b R r D.divisors
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : Algebra K X.functionField := fieldAlgebra (algebraMap K A) f
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 := D.cotangent_rank_two r
  letI : Algebra K Γ(X,V'.U) := sectionAlgebra (algebraMap K A) f V'.U
  letI : Algebra K Γ(X,V'.V) := sectionAlgebra (algebraMap K A) f V'.V
  letI : Algebra K Γ(X,V'.over) := sectionAlgebra (algebraMap K A) f V'.over
  let snc : D.transverse :=
    Crossings.transverse D (Classical.choose nodes) (abc_diagonal_bounds b R).1
      (b.realized_tree R).isAcyclic R.simple
  obtain ⟨d, B, _divisor, centered⟩ :=
    exists_power_atlas_of_ABC_resolution b R r D nodes rat
  obtain ⟨scalar⟩ :=
    CodimOne.scalarCover snc (D.normal r) (Classical.choose nodes) centered
  let G : LineFrameGeometry D X.functionField := {
    nodes := nodes
    rational := (resolution_rational_iff_cartier r D.divisors).mp rat
    snc := snc
    power := d
    charts := B
    cover := scalar }
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
    Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  let S : X.Modules := (D.ambient.equations snc).presentation.logSheaf
  let L : X.Modules :=
    D.divisors.logLine (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))
  letI : S.IsCoherent := (D.ambient.equations snc).log_coherent
  letI : L.IsCoherent := D.divisors.logLine_coherent
    (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))
  refine ⟨C', V', D, ?_⟩
  exact ⟨G.canonical b R⟩

end ABCResolution

end QHD.StacksBridge

#print axioms QHD.StacksBridge.LineFrameGeometry.canonical
#print axioms QHD.StacksBridge.exists_canonical_geometry_of_full_exceptional_divisor
