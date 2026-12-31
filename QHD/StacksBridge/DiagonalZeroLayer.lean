import QHD.StacksBridge.SegreDiagonalIdeal
import QHD.StacksBridge.GiraudNoether
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The zeroth diagonal layer by multiplication

The degree-zero normal symbol needs no comparison with differential
forms. Multiplication maps the Segre power onto the doubled ordinary
power. Its kernel is the first step of the filtration in high degree.
-/

noncomputable section

open scoped TensorProduct

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
  (U : Submodule K R)

theorem diagonal_mul_image (t : R) :
    t ∈ U * U ↔ ∃ z ∈ segre U, diagonalMul K R z = t := by
  constructor
  · intro ht
    refine Submodule.mul_induction_on ht
      (C := fun u => ∃ z ∈ segre U, diagonalMul K R z = u) ?_ ?_
    · intro a ha b hb
      exact ⟨_, pure_mem ha hb, rfl⟩
    · rintro a b ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
      exact ⟨_, (segre U).add_mem hz hw, map_add _ _ _⟩
  · rintro ⟨z, hz, rfl⟩
    refine segre_ind hz (P := fun w => diagonalMul K R w ∈ U * U) ?_ ?_
    · intro a ha b hb
      exact Submodule.mul_mem_mul ha hb
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

theorem eventual_minor_kernel [Module.Finite K U] :
    ∃ N, ∀ n : ℕ, N ≤ n → ∀ z ∈ segre U ^ (n + 1),
      diagonalMul K R z = 0 ↔ z ∈ segre U ^ n * minors U := by
  letI := segre_finite U
  have hB : minors U ≤ segre U := skew_le (flip_stable U)
  letI : Module.Finite K (minors U) := finite_smaller hB
  obtain ⟨a, ha⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (minors U))
  obtain ⟨b, hb⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (segre U))
  have hc : Stable a b (numerator (segre U) (minors U)) := by
    rw [numerator_eq ha hb]
    exact blocks_stable a b
  obtain ⟨N, hN⟩ := chart_bound hc (denominator_stable ha hb)
    (numerator_eq ha hb).le (denominator_le hB)
  refine ⟨N, fun n hn z hz => ?_⟩
  constructor
  · intro he
    have hc' : z ∈ numerator (segre U) (minors U) 0 (n + 1) := by
      rwa [numerator, pow_zero, mul_one]
    have h : z ∈ denominator (segre U) (minors U) 0 (n + 1) := by
      refine hN 0 (n + 1) (by omega) z hc' (fun x hx => ⟨n + 1, ?_⟩)
      have hxb : x ∈ segre U := by rw [← hb]; exact Submodule.subset_span hx
      rw [show n + 1 + (n + 1) = n + (n + 1) + 1 by omega, denominator, pow_one]
      exact clear_diagonal_relation n (Submodule.pow_mem_pow _ hxb _) hz he
    rwa [denominator, pow_one] at h
  · intro h
    refine Submodule.mul_induction_on h (C := fun t => diagonalMul K R t = 0) ?_ ?_
    · intro r _ s hs
      rw [map_mul, minor_vanishes hs, mul_zero]
    · intro r s hr hs
      rw [map_add, hr, hs, add_zero]

theorem diagonal_zero [Module.Finite K U] :
    ∃ N, ∀ n : ℕ, N ≤ n →
      Nonempty (diagonalPiece U n 0 ≃ₗ[K] (U ^ (2 * (n + 1)) : Submodule K R)) := by
  obtain ⟨N, hN⟩ := eventual_minor_kernel U
  refine ⟨N, fun n hn => ?_⟩
  unfold diagonalPiece
  rw [pow_zero, mul_one, pow_one, two_mul, pow_add U]
  let M := segre U ^ (n + 1)
  let P := U ^ (n + 1) * U ^ (n + 1)
  have he (t : R) : t ∈ P ↔ ∃ z ∈ M, diagonalMul K R z = t := by
    unfold M P
    rw [← segre_pow]
    exact diagonal_mul_image _ _
  let f : M →ₗ[K] P := ((diagonalMul K R).toLinearMap.comp M.subtype).codRestrict P
    (fun z => (he _).mpr ⟨z.val, z.property, rfl⟩)
  have onto : Function.Surjective f := by
    intro t
    obtain ⟨z, hz, ht⟩ := (he _).mp t.property
    exact ⟨⟨z, hz⟩, Subtype.ext ht⟩
  have hk : (segre U ^ n * minors U).comap M.subtype = LinearMap.ker f := by
    ext z
    change z.val ∈ segre U ^ n * minors U ↔ f z = 0
    rw [← hN n hn _ z.property]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective onto)⟩

end QHD.StacksBridge.Noether
