import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Tower

/-! # A primitive element with one uniform denominator

For a finite extension of domains in characteristic zero, the primitive
element of the field extension can be taken from the larger ring.
Clearing coefficients on a finite spanning set then gives d A ⊆ R[α].
-/

noncomputable section

open Polynomial

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable (R A : Type) [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [FaithfulSMul R A] [Module.Finite R A]

section Fields

variable (K L : Type) [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
    [Algebra R L] [Algebra A L] [Algebra K L] [IsFractionRing A L]
    [IsScalarTower R A L] [IsScalarTower R K L]

include R A in
theorem finite_fraction_extension : FiniteDimensional K L := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R A).FG)
  have hi : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp (FaithfulSMul.algebraMap_injective R A)
  have h : (Ideal.span ({1} : Set A) : Set A) ⊆ Submodule.span R (s : Set A) := by
    rw [hs]
    exact fun _ _ => trivial
  have he := IsFractionRing.ideal_span_singleton_map_subset R (K := K) (L := L) hi h
  rw [map_one, Ideal.span_singleton_one] at he
  refine ⟨Submodule.fg_def.mpr ⟨_, s.finite_toSet.image (algebraMap A L), ?_⟩⟩
  exact eq_top_iff.mpr fun x _ => he (show x ∈ (⊤ : Ideal L) from trivial)

theorem multiple_in_source (z : L) :
    ∃ (a : A) (d : R), d ≠ 0 ∧ algebraMap R L d * z = algebraMap A L a := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A z
  obtain ⟨c, d, hd, he⟩ :=
    Algebra.IsAlgebraic.exists_smul_eq_mul R a (nonZeroDivisors.ne_zero hb)
  refine ⟨c, d, hd, ?_⟩
  rw [IsScalarTower.algebraMap_apply R A L, ← mul_div_assoc,
    div_eq_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb),
    ← map_mul, ← map_mul, ← Algebra.smul_def, he, mul_comm b c]

include R in
theorem primitive_in_source [CharZero K] :
    ∃ a : A, Algebra.adjoin K ({algebraMap A L a} : Set L) = ⊤ := by
  letI := finite_fraction_extension R A K L
  let B := Field.powerBasisOfFiniteOfSeparable K L
  obtain ⟨a, d, hd, he⟩ := multiple_in_source R A L B.gen
  have hn : algebraMap R K d ≠ 0 :=
    fun h => hd (IsFractionRing.injective R K (h.trans (map_zero _).symm))
  refine ⟨a, PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := B) ?_⟩
  have e : (algebraMap R K d)⁻¹ • (algebraMap A L a) = B.gen := by
    rw [← he, IsScalarTower.algebraMap_apply R K L, ← Algebra.smul_def, inv_smul_smul₀ hn]
  rw [← e]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton K _) _

theorem integral_polynomial_multiple (a : A)
    (ha : Algebra.adjoin K ({algebraMap A L a} : Set L) = ⊤) (x : A) :
    ∃ d : R, d ≠ 0 ∧ d • x ∈ Algebra.adjoin R ({a} : Set A) := by
  have hx : algebraMap A L x ∈ Algebra.adjoin K ({algebraMap A L a} : Set L) := by
    rw [ha]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨P, hP⟩ := hx
  change aeval (algebraMap A L a) P = algebraMap A L x at hP
  obtain ⟨d, hd, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) P
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors R) P, ?_⟩
  apply IsFractionRing.injective A L
  change algebraMap A L (aeval a (IsLocalization.integerNormalization (nonZeroDivisors R) P)) =
    algebraMap A L (d • x)
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap K, e,
    ← IsScalarTower.algebraMap_smul K d P, map_smul, hP, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply R K L, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply R A L]

end Fields

theorem clear_module_generators (N : Submodule R A)
    (h : ∀ x : A, ∃ d : R, d ≠ 0 ∧ d • x ∈ N) :
    ∃ d : R, d ≠ 0 ∧ ∀ x : A, d • x ∈ N := by
  classical
  have hf (s : Finset A) : ∃ d : R, d ≠ 0 ∧ ∀ x ∈ s, d • x ∈ N := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨d, hd, ha⟩ := h a
      obtain ⟨c, hc, hcs⟩ := ih
      refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · rw [mul_smul]
        exact N.smul_mem c ha
      · rw [mul_comm, mul_smul]
        exact N.smul_mem d (hcs x hx)
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R A).FG)
  obtain ⟨d, hd, hds⟩ := hf s
  refine ⟨d, hd, fun x => ?_⟩
  have hx : x ∈ Submodule.span R (s : Set A) := by rw [hs]; trivial
  refine Submodule.span_induction (p := fun y _ => d • y ∈ N) hds ?_ ?_ ?_ hx
  · rw [smul_zero]
    exact N.zero_mem
  · intro y z _ _ hy hz
    rw [smul_add]
    exact N.add_mem hy hz
  · intro r y _ hy
    rw [smul_comm d r]
    exact N.smul_mem r hy

theorem exists_integral_primitive [CharZero R] :
    ∃ (a : A) (d : R), d ≠ 0 ∧ ∀ x : A, ∃ P : Polynomial R,
      aeval a P = algebraMap R A d * x := by
  let K := FractionRing R
  let L := FractionRing A
  letI : Algebra K L := FractionRing.liftAlgebra R L
  obtain ⟨a, ha⟩ := primitive_in_source R A K L
  obtain ⟨d, hd, h⟩ := clear_module_generators R A
    (Algebra.adjoin R ({a} : Set A)).toSubmodule (integral_polynomial_multiple R A K L a ha)
  refine ⟨a, d, hd, fun x => ?_⟩
  have hx := h x
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval, Algebra.smul_def] at hx
  exact hx

end QHD.StacksBridge.Analytification
