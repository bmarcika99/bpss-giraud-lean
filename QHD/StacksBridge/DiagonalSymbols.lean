import QHD.StacksBridge.SegreDiagonalIdeal

/-! # Transition of affine normal symbols

On an integral surface, fix a basis of the generic symmetric
differentials. The space in degree q has q+1 coordinates. A symbol
in a product chart has scalar action through multiplication on the
diagonal. Its local kernel and this scalar law determine the overlap
test for every twist.
-/

noncomputable section

open scoped TensorProduct

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {K : Type*} [Field K] {R : Type*} [CommRing R] [Algebra K R]
  {U : Submodule K R} {x y i j z : R ⊗[K] R} {q : ℕ}

theorem symbol_times_ratio (hx : x ∈ segre U) (hy : y ∈ segre U) (hi : x * i = 1)
    (hz : z ∈ diagonalPower U i q) (n : ℕ) :
    (i * y) ^ n * z ∈ diagonalPower U i q := by
  rw [← normalized_minors hx hi, affine_power_iff hx hi] at hz ⊢
  obtain ⟨k, hk⟩ := hz
  refine ⟨n + k, ?_⟩
  have he : x ^ (n + k + q) * ((i * y) ^ n * z) =
      (x * i) ^ n * (y ^ n * (x ^ (k + q) * z)) := by
    rw [Nat.add_assoc, pow_add x n, mul_pow, mul_pow]
    ring
  rw [he, hi, one_pow, one_mul, pow_add (segre U), mul_assoc]
  exact Submodule.mul_mem_mul (Submodule.pow_mem_pow (segre U) hy n) hk

theorem symbol_change_chart (hx : x ∈ segre U) (hy : y ∈ segre U)
    (hi : x * i = 1) (hj : y * j = 1) (hz : z ∈ diagonalPower U j q) :
    ∃ m : ℕ, ∀ n : ℕ, (i * y) ^ (m + n) * z ∈ diagonalPower U i q := by
  rw [← normalized_minors hy hj, affine_power_iff hy hj] at hz
  obtain ⟨k, hk⟩ := hz
  have h : (i * y) ^ (k + q) * z ∈ diagonalPower U i q := by
    rw [← normalized_minors hx hi, affine_power_iff hx hi]
    refine ⟨k, ?_⟩
    rw [← mul_assoc, ← mul_pow, ← mul_assoc x i y, hi, one_mul]
    exact hk
  refine ⟨k + q, fun n => ?_⟩
  rw [Nat.add_comm (k + q), pow_add, mul_assoc]
  exact symbol_times_ratio hx hy hi h n

abbrev genericForms (R : Type*) (q : ℕ) := Fin (q + 1) → R

/-- Sufficient local data in a fixed normal degree. These maps do not
depend on the power of the polarization. -/
def SymbolMaps {ι : Type*} (P Q : ι → Submodule K (R ⊗[K] R))
    (H : ι → Submodule K (genericForms R q)) : Prop :=
  ∃ σ : ∀ x, P x →ₗ[K] H x,
    (∀ x, Function.Surjective (σ x)) ∧
    (∀ x (r : P x), σ x r = 0 ↔ r.val ∈ Q x) ∧
    ∀ x y (r : P x) (s : P y) (c : R ⊗[K] R), c * r.val = s.val →
      (σ y s).val = diagonalMul K R c • (σ x r).val

theorem ratio_cancel (t u : R ⊗[K] R) (hu : u * t = 1) (k : ℕ)
    (r s : genericForms R q) (h : diagonalMul K R (t ^ k) • r = diagonalMul K R (t ^ k) • s) :
    r = s := by
  have back (v : genericForms R q) :
      diagonalMul K R (u ^ k) • (diagonalMul K R (t ^ k) • v) = v := by
    rw [← mul_smul, ← map_mul, ← mul_pow, hu, one_pow, map_one, one_smul]
  rw [← back r, h, back]

theorem symbol_overlap {ι : Type*} {P Q : ι → Submodule K (R ⊗[K] R)}
    {H : ι → Submodule K (genericForms R q)} (σ : ∀ x, P x →ₗ[K] H x)
    (ker : ∀ x (r : P x), σ x r = 0 ↔ r.val ∈ Q x)
    (act : ∀ x y (r : P x) (s : P y) (c : R ⊗[K] R), c * r.val = s.val →
      (σ y s).val = diagonalMul K R c • (σ x r).val)
    (a b : ι) (r : P a) (s : P b) (t u : R ⊗[K] R) (hu : u * t = 1)
    (hr : ∀ n : ℕ, t ^ n * r.val ∈ P a)
    (hs : ∃ m : ℕ, ∀ n : ℕ, t ^ (m + n) * s.val ∈ P a)
    (hQ : ∀ z ∈ Q a, ∀ n : ℕ, t ^ n * z ∈ Q a) (d : ℕ) :
    (σ a r).val = diagonalMul K R (t ^ d) • (σ b s).val ↔
      ∃ k : ℕ, t ^ k * (r.val - t ^ d * s.val) ∈ Q a := by
  obtain ⟨m, hm⟩ := hs
  have test (k : ℕ) (hk : t ^ (k + d) * s.val ∈ P a) :
      t ^ k * (r.val - t ^ d * s.val) ∈ Q a ↔
      diagonalMul K R (t ^ k) • (σ a r).val =
        diagonalMul K R (t ^ k) • (diagonalMul K R (t ^ d) • (σ b s).val) := by
    let r' : P a := ⟨_, hr k⟩
    let s' : P a := ⟨_, hk⟩
    have e : (r' - s').val = t ^ k * (r.val - t ^ d * s.val) := by
      change t ^ k * r.val - t ^ (k + d) * s.val = _
      rw [mul_sub, pow_add, mul_assoc]
    rw [← e, ← ker, map_sub, sub_eq_zero]
    have hval : σ a r' = σ a s' ↔ (σ a r').val = (σ a s').val :=
      ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [hval, act a a r r' (t ^ k) rfl, act b a s s' (t ^ (k + d)) rfl,
      pow_add, map_mul, mul_smul]
  constructor
  · intro h
    exact ⟨m, (test m (hm d)).mpr (congrArg (fun v => diagonalMul K R (t ^ m) • v) h)⟩
  · rintro ⟨k, hk⟩
    have e : t ^ (m + k) * (r.val - t ^ d * s.val) ∈ Q a := by
      rw [pow_add, mul_assoc]
      exact hQ _ hk m
    exact ratio_cancel t u hu (m + k) _ _
      ((test (m + k) (by rw [Nat.add_assoc]; exact hm (k + d))).mp e)

end QHD.StacksBridge.Noether
