import QHD.StacksBridge.PuncturedCohomology
import QHD.StacksBridge.TopDegreeStabilization
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

/-!
# Stabilization for a proper surface resolution over a local base

The geometry assumed is a projective embedding, the dimensions of the fibres,
and the support of the chosen exceptional ideal. No finite-support, annihilation or
higher-cohomology-vanishing assumption remains.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions Stacks.Algebraization
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

/-- Identify the extended base ideal with the inverse image of the corresponding
ideal on the affine base.  Proof adapted from AxiomMath/Stacks (Apache-2.0),
`StacksFrontier/AlgebraicGeometry/PuncturedSpectrumPicard/PrincipalPowerSubscheme.lean`,
`Stacks.PuncturedSpectrumPicard.baseIdealSheaf_eq_comap`.  Keep this elementary
calculation local rather than importing the punctured-spectrum machinery. -/
private theorem baseIdealSheaf_eq_comap_local (A : Type u) [CommRing A]
    (I : Ideal A) {X : Scheme.{u}} (g : X ⟶ Spec (.of A)) :
    baseIdealSheaf A I g =
      (Scheme.IdealSheafData.ofIdealTop
        (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)).comap g := by
  classical
  apply Scheme.IdealSheafData.ext
  ext U
  let J : (Spec (.of A)).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)
  rw [Stacks.IdealSheaf.ideal_comap_appLE J g
    ⟨⊤, isAffineOpen_top _⟩ U (by simp)]
  simp [baseIdealSheaf, Stacks.Cohomology.FormalFunctions.baseIdeal, J, Ideal.map_map,
    Scheme.Hom.appLE, Scheme.Hom.appTop]
  rfl

/-- The extended base ideal cuts out the inverse image of its zero locus.
    Uses the existing equality of the extended ideal with the ideal-sheaf
    inverse image and the affine description of that inverse image. -/
theorem support_base_ideal_eq_preimage {A : Type u} [CommRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (I : Ideal A) :
    ((baseIdealSheaf A I f).support : Set X) = f.base ⁻¹' PrimeSpectrum.zeroLocus (I : Set A) := by
  rw [baseIdealSheaf_eq_comap_local A I f,
    Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Scheme.IdealSheafData.coe_support_ofIdealTop, AlgebraicGeometry.Spec_zeroLocus]
  change f.base ⁻¹' PrimeSpectrum.zeroLocus
    ((Ideal.comap (Scheme.ΓSpecIso (.of A)).inv.hom
      (Ideal.map (Scheme.ΓSpecIso (.of A)).inv.hom I) : Ideal A) : Set A) = _
  have hb := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv
  rw [Ideal.comap_map_of_surjective' _ hb.2 I, (RingHom.injective_iff_ker_eq_bot _).mp hb.1]
  simp

/-- The maximal ideal cuts out exactly the closed point. -/
theorem zero_locus_maximal_ideal (A : Type u) [CommRing A] [IsLocalRing A] :
    PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal A : Set A) =
      {IsLocalRing.closedPoint A} := by
  apply le_antisymm
  · intro q hq
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_singleton_iff] at *
    exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal q.isPrime.ne_top) hq)
  · rintro q rfl
    exact fun x hx => hx

/-- Stabilization on the powers of the actual ideal of the exceptional
    divisor. The support equation is geometric, not a cohomology axiom. -/
theorem eventual_bijective_resolution_h1 {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [IsProper f] (J : X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (hproj : HasProjectiveEmbedding A X)
    (hclosed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ ((1 : ℕ) : WithBot ℕ∞))
    (hpunctured : ∀ q : PrimeSpectrum A, q ≠ IsLocalRing.closedPoint A →
      topologicalKrullDim (f.fiber q) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (hE : (J.support : Set X) = f.base ⁻¹' {IsLocalRing.closedPoint A}) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Bijective (idealCohomologyProj A f J F 1 n) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hsupp : (baseIdealSheaf A (IsLocalRing.maximalIdeal A) f).support = J.support := by
    apply TopologicalSpace.Closeds.ext
    calc
      ((baseIdealSheaf A (IsLocalRing.maximalIdeal A) f).support : Set X) =
          f.base ⁻¹' PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal A : Set A) :=
        support_base_ideal_eq_preimage (A := A) f (IsLocalRing.maximalIdeal A)
      _ = f.base ⁻¹' {IsLocalRing.closedPoint A} :=
        congrArg (fun s : Set (PrimeSpectrum A) => f.base ⁻¹' s)
          (zero_locus_maximal_ideal A)
      _ = (J.support : Set X) := hE.symm
  have hsep : IsSeparated (f ≫ terminal.from (Spec (.of A))) := inferInstance
  rw [terminal.comp_from] at hsep
  have : X.IsSeparated := ⟨hsep⟩
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_projective_resolution_cover f hproj hclosed
  let B : OpenCech.Cover X := ⟨U, V, hU, hV, hUV⟩
  exact eventual_bijective_h1_same_support_of_two_affines f (IsLocalRing.maximalIdeal A) J F B
    (h1_radical_annihilator f F hpunctured) hsupp
    (fun n => ideal_power_h2_zero f J n F hproj hclosed)

/-- The resulting isomorphism is the actual restriction map. -/
noncomputable def resolutionH1RestrictionEquiv {A : Type u} [CommRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (J : X.IdealSheafData) (F : X.Modules)
    (n : ℕ) (h : Function.Bijective (idealCohomologyProj A f J F 1 n)) :
    cohomologyOverBase A f 1 F ≃ₗ[A]
      cohomologyOverBase A f 1 (idealPowerQuotient J n F) :=
  LinearEquiv.ofBijective (idealCohomologyProj A f J F 1 n) h

end QHD.StacksBridge

#print axioms QHD.StacksBridge.support_base_ideal_eq_preimage
#print axioms QHD.StacksBridge.zero_locus_maximal_ideal
#print axioms QHD.StacksBridge.eventual_bijective_resolution_h1
#print axioms QHD.StacksBridge.resolutionH1RestrictionEquiv
