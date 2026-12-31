import QHD.StacksBridge.NoetherInvolution
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-! # The Segre square and the factor swap

The horizontal degree n part is the tensor square of the degree n
space, including when products of sections satisfy relations. Its
trace is the dimension of that space. The vertical generators are the
differences of the two orders of a pure tensor.
-/

noncomputable section

open scoped TensorProduct
open Module

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]

def segre (U : Submodule K R) : Submodule K (R ⊗[K] R) :=
  LinearMap.range (TensorProduct.mapIncl U U)

theorem pure_mem {U : Submodule K R} {x y : R} (hx : x ∈ U) (hy : y ∈ U) :
    x ⊗ₜ[K] y ∈ segre U :=
  ⟨(⟨x, hx⟩ : U) ⊗ₜ[K] (⟨y, hy⟩ : U), rfl⟩

theorem segre_ind {U : Submodule K R} {P : R ⊗[K] R → Prop}
    {z : R ⊗[K] R} (hz : z ∈ segre U)
    (hp : ∀ x ∈ U, ∀ y ∈ U, P (x ⊗ₜ[K] y))
    (ha : ∀ x y, P x → P y → P (x + y)) : P z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul x y => exact hp x.val x.property y.val y.property
  | add s t hs ht => rw [map_add]; exact ha _ _ hs ht

theorem segre_mul (U V : Submodule K R) : segre (U * V) = segre U * segre V := by
  apply le_antisymm
  · intro z hz
    refine segre_ind hz (P := fun t => t ∈ segre U * segre V) ?_
      (fun _ _ => Submodule.add_mem _)
    intro x hx y hy
    refine Submodule.mul_induction_on hx (C := fun u => u ⊗ₜ[K] y ∈ segre U * segre V) ?_ ?_
    · intro a ha b hb
      refine Submodule.mul_induction_on hy
        (C := fun v => (a * b) ⊗ₜ[K] v ∈ segre U * segre V) ?_ ?_
      · intro c hc d hd
        rw [← Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.mul_mem_mul (pure_mem ha hc) (pure_mem hb hd)
      · intro c d hc hd
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hc hd
    · intro u v hu hv
      rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ hu hv
  · refine Submodule.mul_le.mpr fun x hx y hy => ?_
    refine segre_ind hx (P := fun t => t * y ∈ segre (U * V)) ?_ ?_
    · intro a ha c hc
      refine segre_ind hy (P := fun t => a ⊗ₜ[K] c * t ∈ segre (U * V)) ?_ ?_
      · intro b hb d hd
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact pure_mem (Submodule.mul_mem_mul ha hb) (Submodule.mul_mem_mul hc hd)
      · intro u v hu hv
        rw [mul_add]
        exact Submodule.add_mem _ hu hv
    · intro u v hu hv
      rw [add_mul]
      exact Submodule.add_mem _ hu hv

theorem segre_one : segre (1 : Submodule K R) = 1 := by
  apply le_antisymm
  · intro z hz
    refine segre_ind hz (P := fun t => t ∈ (1 : Submodule K (R ⊗[K] R))) ?_
      (fun _ _ => Submodule.add_mem _)
    intro x hx y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_one.mp hy
    apply Submodule.mem_one.mpr
    refine ⟨r * s, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      TensorProduct.smul_tmul_smul]
  · intro z hz
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hz
    rw [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
    have h : (1 : R) ∈ (1 : Submodule K R) := Submodule.mem_one.mpr ⟨1, map_one _⟩
    exact Submodule.smul_mem _ r (pure_mem h h)

theorem segre_pow (U : Submodule K R) (n : ℕ) : segre (U ^ n) = segre U ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, segre_one]
  | succ n ih => rw [pow_succ, segre_mul, ih, pow_succ]

theorem segre_finite (U : Submodule K R) [Module.Finite K U] :
    Module.Finite K (segre U) := by
  unfold segre
  exact Module.Finite.range _

abbrev flipFactors (K : Type*) (R : Type*) [Field K] [CommRing R] [Algebra K R] :=
  Algebra.TensorProduct.comm K R R

def minors (U : Submodule K R) : Submodule K (R ⊗[K] R) :=
  skew (flipFactors K R) (segre U)

theorem flip_involutive : Function.Involutive (flipFactors K R) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem flip_stable (U : Submodule K R) : ∀ z ∈ segre U, flipFactors K R z ∈ segre U := by
  intro z hz
  refine segre_ind hz (P := fun t => flipFactors K R t ∈ segre U) ?_ ?_
  · intro x hx y hy
    exact pure_mem hy hx
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem trace_flip (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] :
    LinearMap.trace K _ (TensorProduct.comm K V V).toLinearMap = (finrank K V : K) := by
  classical
  let e := Module.finBasis K V
  let M := LinearMap.toMatrix (e.tensorProduct e) (e.tensorProduct e)
    (TensorProduct.comm K V V).toLinearMap
  have hd (i j : Fin (finrank K V)) : M (i, j) (i, j) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp [M, LinearMap.toMatrix_apply, Finsupp.single_apply]
    · simp [M, LinearMap.toMatrix_apply, Finsupp.single_apply, h, Ne.symm h]
  rw [LinearMap.trace_eq_matrix_trace K (e.tensorProduct e)]
  change Matrix.trace M = _
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [Matrix.diag_apply, hd]

theorem segre_trace (U : Submodule K R) [Module.Finite K U] :
    ∃ T : segre U →ₗ[K] segre U, (∀ z, (T z).val = flipFactors K R z.val) ∧
      LinearMap.trace K _ T = (finrank K U : K) := by
  let e : (U ⊗[K] U) ≃ₗ[K] segre U := LinearEquiv.ofInjective
    (TensorProduct.mapIncl U U) (Module.Flat.tensorProduct_mapIncl_injective_of_right U U)
  let t : (U ⊗[K] U) →ₗ[K] (U ⊗[K] U) := (TensorProduct.comm K U U).toLinearMap
  refine ⟨e.conj t, ?_, ?_⟩
  · intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change TensorProduct.mapIncl U U (t w) = flipFactors K R (TensorProduct.mapIncl U U w)
    induction w using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · calc
      LinearMap.trace K (segre U) (e.conj t) = LinearMap.trace K (U ⊗[K] U) t :=
        LinearMap.trace_conj' (R := K) (M := U ⊗[K] U) (N := segre U) t e
      _ = (finrank K U : K) := trace_flip K U

/-- The diagonal trace identity in every degree, before Serre vanishing. -/
theorem alt_segre [CharZero K] (U : Submodule K R) [Module.Finite K U] (n : ℕ) :
    alt (dim (segre U) (minors U)) n 0 = (finrank K (U ^ n : Submodule K R) : ℤ) := by
  letI := segre_finite U
  letI : Module.Finite K (minors U) := by unfold minors skew; infer_instance
  letI : Module.Finite K (U ^ n : Submodule K R) := by
    have h : (U ^ n * U ^ 0 : Submodule K R) = U ^ n := by
      rw [pow_zero, mul_one]
    rw [← h]
    exact finite_block U U n 0
  have h : ∃ T : (segre U ^ n * minors U ^ 0 : Submodule K (R ⊗[K] R)) →ₗ[K]
      (segre U ^ n * minors U ^ 0 : Submodule K (R ⊗[K] R)),
      (∀ z, (T z).val = (-1 : K)^0 • flipFactors K R z.val) ∧
      LinearMap.trace K _ T = (finrank K (U ^ n : Submodule K R) : K) := by
    rw [pow_zero, mul_one, ← segre_pow]
    simpa only [pow_zero, one_smul] using segre_trace (U ^ n)
  obtain ⟨T, ht, htr⟩ := h
  have hsk : ∀ z ∈ segre U, flipFactors K R z - z ∈ minors U :=
    fun z hz => ⟨z, hz, rfl⟩
  have e := (alt_trace (flip_stable U) hsk (skew_action flip_involutive (segre U))
    (skew_le (flip_stable U)) n 0 T ht).trans htr
  apply Int.cast_injective (α := K)
  rw [Int.cast_natCast]
  exact e

end QHD.StacksBridge.Noether
