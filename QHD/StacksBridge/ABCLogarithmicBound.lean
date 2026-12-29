import QHD.StacksBridge.LogTangentPresentation
import QHD.StacksBridge.ABCCanonicalGeometry
import QHD.StacksBridge.CanonicalLogGeometry

/-! # The BPSS inequality on the exceptional divisor

The logarithmic sheaf in the statement is the intersection of the
geometric normal kernels. The two affine charts and their equations
occur only in the proof. The same calculation gives the exact correction
from logarithmic to ordinary tangent cohomology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v w

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech LogTangent

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 560000

attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of A)} {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- Finiteness for both terms, the Giraud bound and the normal bundle
correction, transported along the comparison of the two kernels. -/
theorem CanonicalGeometry.intrinsic_logarithmic_formula
    [Algebra ℚ K] [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    {ρ : K →+* A} {E : ι → X.IdealSheafData}
    {O S L N : X.Modules} [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    {H : Type w} [Field H] [Algebra K H]
    (G : CanonicalGeometry ρ f E M O S L H)
    (r : ExceptionalFamily f E) (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (D : TangentRestriction G.component M S (tangentSheaf (resolutionOver ρ f)) N)
    (e : logarithmicTangentSheaf (resolutionOver ρ f) E ≅ S) :
    let P := logarithmicTangentSheaf (resolutionOver ρ f) E
    let T := tangentSheaf (resolutionOver ρ f)
    FiniteDimensional K (fieldH ρ f 1 P) ∧ FiniteDimensional K (fieldH ρ f 1 T) ∧
      (hDim ρ f 1 P : ℤ) + M.matrixFramingSum ≤ 0 ∧
      (hDim ρ f 1 T : ℤ) = hDim ρ f 1 P + ∑ i, (-M.entry i i - 1) := by
  letI : FiniteDimensional K (fieldH ρ f 1 (twisted E S 0)) :=
    twisted_finite ρ f E S r (layers_finite_of_components ρ f E S G.finiteS) (B := 0) le_rfl
  letI : FiniteDimensional K (fieldH ρ f 1 S) :=
    Module.Finite.equiv (fieldEquiv ρ f 1 (OpenCech.Pluri.origin E S))
  have hd := (abc_diagonal_bounds b a).1
  letI : FiniteDimensional K (fieldH ρ f 1 N) := (D.normal_dimensions hd).2.1
  let C := ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero
  have he : C.ShortExact := D.seq.exactness
  have bound := G.logarithmic_bound_from_canonical_geometry r b a
  have correction := canonical_tangent_h1 r G D hd
  rw [← hDim_iso ρ f 1 e] at bound correction
  exact ⟨Module.Finite.equiv (fieldEquiv ρ f 1 e.symm),
    finite_middle (field_exact ρ f C he 1),bound,correction⟩

variable [CharZero K] [Algebra K A] [IsLocalRing A]
    {C : ι → EmbeddedLine (algebraMap K A) f}

/-- Construct the comparison on the chosen pair of charts. The lines may
have been reparametrized, but their ideal sheaves are unchanged. -/
theorem LineFrameGeometry.logarithmic_cohomology
    [IsNoetherianRing A] [IsProper f]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]
    {E : ι → X.IdealSheafData} {V : OpenCech.Cover X} {D : TangentCharts C E M V}
    {H : Type w} [Field H] [Algebra K H] (G : LineFrameGeometry D H)
    (r : ExceptionalFamily f E) (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    let S := logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) E
    let T := tangentSheaf (resolutionOver (algebraMap K A) f)
    FiniteDimensional K (fieldH (algebraMap K A) f 1 S) ∧
    FiniteDimensional K (fieldH (algebraMap K A) f 1 T) ∧
      (hDim (algebraMap K A) f 1 S : ℤ) + M.matrixFramingSum ≤ 0 ∧
      (hDim (algebraMap K A) f 1 T : ℤ) =
        hDim (algebraMap K A) f 1 S + ∑ i, (-M.entry i i - 1) := by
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
  let A₀ := G.canonical b a
  obtain ⟨e,_⟩ := D.exists_logarithmicTangentIso G.snc
  have hc : A₀.component = C := rfl
  have seq : TangentRestriction A₀.component M N.presentation.logSheaf
      (tangentSheaf (resolutionOver (algebraMap K A) f)) (normalSum C M) := by
    rw [hc]
    exact N.presentation.restriction
  exact A₀.intrinsic_logarithmic_formula r b a seq e

variable [Algebra.EssFiniteType K A]

/-- The intrinsic logarithmic estimate for a full ABC exceptional divisor.
The resolution supplies the affine charts, canonical power and line frames. -/
theorem abc_logarithmic_cohomology
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical) :
    let S := logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) (lineIdeals C)
    let T := tangentSheaf (resolutionOver (algebraMap K A) f)
    FiniteDimensional K (fieldH (algebraMap K A) f 1 S) ∧
    FiniteDimensional K (fieldH (algebraMap K A) f 1 T) ∧
      (hDim (algebraMap K A) f 1 S : ℤ) + M.matrixFramingSum ≤ 0 ∧
      (hDim (algebraMap K A) f 1 T : ℤ) =
        hDim (algebraMap K A) f 1 S + ∑ i, (-M.entry i i - 1) := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  have r := H.family proj iso
  letI : IsIntegral X := resolution_integral_cartier b a r H.configuration
  obtain ⟨Y,V,⟨D⟩⟩ := exists_resolution_charts_cartier b a r H.configuration rat
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 := D.cotangent_rank_two r
  letI : Algebra K X.functionField := CodimOne.fieldAlgebra (algebraMap K A) f
  let P := PluricanonicalGeometry.of_resolution b a D nodes
    ((resolution_rational_iff_cartier r H.configuration).mp rat)
  let G := (P.toDivisorial r (abc_diagonal_bounds b a).1).toLineFrame
  exact G.logarithmic_cohomology r b a

/-- The BPSS inequality with rationality stated as vanishing of H¹ of
the structure sheaf. No numerical rationality certificate is required. -/
theorem abc_logarithmic_bound
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))) :
    (hDim (algebraMap K A) f 1
      (logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) (lineIdeals C)) : ℤ) +
      M.matrixFramingSum ≤ 0 := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  have rat := (resolution_rational_iff_cartier (H.family proj iso) H.configuration).mpr rational
  exact (abc_logarithmic_cohomology b a proj iso H nodes rat).2.2.1

end QHD.StacksBridge
