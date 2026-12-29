import QHD.StacksBridge.ExceptionalStabilization
import StacksFrontier.AlgebraicGeometry.ProperCoherenceWitness.ChowStalk
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Nakayama

/-!
# Proper cohomology and its support

Tag 02O6, transferred from Gamma(Spec A) to A, and the commutative-algebra
part of the isolated exceptional fibre argument. The scalar-descent proof
is adapted from AxiomMath/Stacks, CompletionFunctor/FullyFaithfulComplete,
commit 0fda22615cc667db43a1f335ab21abba659c976e (Apache-2.0).
Do not import that completion-functor development for this elementary bridge.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

private theorem finite_of_surjective_scalars {R S : Type u} [CommRing R] [CommRing S]
    (phi : R →+* S) (hphi : Function.Surjective phi) (M : Type u) [AddCommGroup M]
    [Module S M] [Module R M] (hsmul : ∀ (r : R) (x : M), r • x = phi r • x)
    (hfin : Module.Finite S M) : Module.Finite R M := by
  obtain ⟨s, hs⟩ := Module.finite_def.mp hfin
  refine Module.finite_def.mpr ⟨s, le_antisymm le_top ?_⟩
  intro x hxtop
  clear hxtop
  have hx : x ∈ Submodule.span S (s : Set M) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    obtain ⟨r, rfl⟩ := hphi c
    rw [← hsmul]
    exact Submodule.smul_mem _ r ha

/-- Proper coherent cohomology over a Noetherian ring is a finite module over
    that ring, with precisely the A-action used by the formal-functions bridge. -/
theorem proper_cohomology_finite (A : Type u) [CommRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (F : X.Modules) [F.IsCoherent] (p : ℕ) :
    Module.Finite A ↥(cohomologyOverBase A f p F) := by
  have hsurj : Function.Surjective (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of A)).inv) :=
    fun y => ⟨(Scheme.ΓSpecIso (.of A)).hom y, by simp⟩
  exact @finite_of_surjective_scalars A ↥Γ(Spec (.of A), ⊤) _ _
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso (.of A)).inv) hsurj
    ↥(cohomologyOverBase A f p F) _
    ((ModuleCat.restrictScalars (Scheme.Hom.appTop f).hom).obj
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).obj F)).isModule
    _ (fun _ _ => rfl)
    (_root_.AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology f F p)

/-- For a finite module, support in V(I) implies the radical-annihilator
    condition used by ExceptionalStabilization. -/
theorem radical_annihilator_of_support {A : Type u} [CommRing A]
    {M : Type u} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (I : Ideal A) (hs : Module.support A M ⊆ PrimeSpectrum.zeroLocus (I : Set A)) :
    I ≤ (Module.annihilator A M).radical := by
  apply (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff (Module.annihilator A M) I).mp
  rw [← Module.support_eq_zeroLocus]
  exact hs

/-- Elementwise torsion outside the maximal ideal implies support at the
    closed point. This does not require the module to be nonzero. -/
theorem support_of_punctured_torsion {A : Type u} [CommRing A] [IsLocalRing A]
    {M : Type u} [AddCommGroup M] [Module A M]
    (h : ∀ q : PrimeSpectrum A, q ≠ IsLocalRing.closedPoint A →
      ∀ x : M, ∃ a : A, a ∉ q.asIdeal ∧ a • x = 0) :
    Module.support A M ⊆ PrimeSpectrum.zeroLocus (IsLocalRing.maximalIdeal A : Set A) := by
  intro q hq
  have heq : q = IsLocalRing.closedPoint A := by
    by_contra hn
    exact (Module.notMem_support_iff'.2 (h q hn)) hq
  subst q
  exact (PrimeSpectrum.mem_zeroLocus _ _).mpr le_rfl

/-- The uniform annihilating power follows from finiteness and the
    elementwise punctured-spectrum vanishing, without assuming finite length. -/
theorem exists_maximalIdeal_annihilating_power {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {M : Type u} [AddCommGroup M]
    [Module A M] [Module.Finite A M]
    (h : ∀ q : PrimeSpectrum A, q ≠ IsLocalRing.closedPoint A →
      ∀ x : M, ∃ a : A, a ∉ q.asIdeal ∧ a • x = 0) :
    ∃ a : ℕ, (IsLocalRing.maximalIdeal A) ^ a • (⊤ : Submodule A M) = ⊥ :=
  exists_annihilating_power (IsLocalRing.maximalIdeal A)
    (radical_annihilator_of_support _ (support_of_punctured_torsion h))

end QHD.StacksBridge

#print axioms QHD.StacksBridge.proper_cohomology_finite
#print axioms QHD.StacksBridge.radical_annihilator_of_support
#print axioms QHD.StacksBridge.support_of_punctured_torsion
#print axioms QHD.StacksBridge.exists_maximalIdeal_annihilating_power
