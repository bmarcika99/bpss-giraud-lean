import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Choose

/-! # Recovering values from weighted traces

On one fibre choose regular functions with identity evaluation matrix.
On every other enumerated fibre the adjugate formula still holds,
including where those same functions become linearly dependent.
-/

noncomputable section

open scoped Matrix

namespace QHD.StacksBridge.Analytification

set_option maxHeartbeats 1000000

variable {ι A : Type} [CommRing A] {m : ℕ} (v : ι → A →+* ℂ)

def fibreMatrix (e : Fin m → ι) (u : Fin m → A) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun k i => v (e k) (u i)

theorem identity_fibreMatrix (hc : ∀ c : ℂ, ∃ a : A, ∀ x, v x a = c)
    (hs : ∀ x y, x ≠ y → ∃ a, v x a ≠ v y a)
    (e : Fin m → ι) (he : Function.Injective e) :
    ∃ u : Fin m → A, fibreMatrix v e u = 1 := by
  classical
  have pair (i j : Fin m) : ∃ a, v (e i) a = 1 ∧ (j ≠ i → v (e j) a = 0) := by
    by_cases h : j = i
    · exact ⟨1, map_one _, fun h' => (h' h).elim⟩
    obtain ⟨a, ha⟩ := hs (e i) (e j) (fun h' => h (he h').symm)
    obtain ⟨b, hb⟩ := hc (v (e j) a)
    obtain ⟨c, hc'⟩ := hc (v (e i) a - v (e j) a)⁻¹
    refine ⟨(a - b) * c, ?_, fun _ => ?_⟩
    · rw [map_mul, map_sub, hb, hc', mul_inv_cancel₀ (sub_ne_zero.mpr ha)]
    · rw [map_mul, map_sub, hb, sub_self, zero_mul]
  choose w hw using pair
  refine ⟨fun i => ∏ j, w i j, ?_⟩
  apply Matrix.ext
  intro k i
  change v (e k) (∏ j, w i j) = (1 : Matrix (Fin m) (Fin m) ℂ) k i
  rw [map_prod, Matrix.one_apply]
  by_cases h : k = i
  · subst k
    rw [if_pos rfl]
    exact Finset.prod_eq_one fun j _ => (hw i j).1
  · rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) ((hw i k).2 h)

theorem trace_matrix_recovery (L E : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ) :
    E *ᵥ ((L * E).adjugate *ᵥ (L *ᵥ z)) = (L * E).det • z := by
  rw [Matrix.adjugate_mul_distrib, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ E E.adjugate, Matrix.mulVec_mulVec _ L.adjugate L,
    Matrix.mul_adjugate, Matrix.adjugate_mul]
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul, Matrix.det_mul, mul_comm E.det L.det]

theorem evaluate_reconstruction (u r : Fin m → A) (M : Matrix (Fin m) (Fin m) A)
    (e : Fin m → ι) (k : Fin m) (L : Matrix (Fin m) (Fin m) ℂ) (z : Fin m → ℂ)
    (hM : (v (e k)).mapMatrix M = L * fibreMatrix v e u)
    (hr : v (e k) ∘ r = L *ᵥ z) :
    v (e k) (∑ i, u i * (M.adjugate *ᵥ r) i) = v (e k) M.det * z k := by
  let φ := v (e k)
  have he : φ (∑ i, u i * (M.adjugate *ᵥ r) i) =
      (fibreMatrix v e u *ᵥ (φ.mapMatrix M.adjugate *ᵥ (φ ∘ r))) k := by
    rw [map_sum, Matrix.mulVec_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, RingHom.map_mulVec] <;> rfl
  change φ.mapMatrix M = L * fibreMatrix v e u at hM
  change φ ∘ r = L *ᵥ z at hr
  change φ (∑ i, u i * (M.adjugate *ᵥ r) i) = φ M.det * z k
  rw [he, φ.map_adjugate, φ.map_det, hM, hr, trace_matrix_recovery] <;> rfl

end QHD.StacksBridge.Analytification
