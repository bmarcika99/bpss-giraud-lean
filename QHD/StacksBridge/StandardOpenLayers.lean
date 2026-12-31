import QHD.StacksBridge.StandardOpenAlgebra
import QHD.StacksBridge.NoetherInvolution

/-! # The Rees subquotient on the standard opens

The grading used for patching is the exponent of A. In row q the
twist of the numerator A^n B^q is n+q. Passing to the denominator
reduces n by one and increases q by one, preserving this twist.
-/

noncomputable section

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]
  {a b : Finset R} {A B : Submodule K R} {x y i z : R}

def numerator (A B : Submodule K R) : Grid K R := fun q n => A ^ n * B ^ q

def denominator (A B : Submodule K R) : Grid K R
  | _, 0 => ⊥
  | q, n + 1 => A ^ n * B ^ (q + 1)

theorem numerator_eq (ha : Submodule.span K (a : Set R) = B)
    (hb : Submodule.span K (b : Set R) = A) : numerator A B = blocks K a b := by
  funext q n
  rw [numerator, blocks, ha, hb, mul_comm]

theorem denominator_le (h : B ≤ A) : denominator A B ≤ numerator A B := by
  intro q n
  cases n with
  | zero => exact bot_le
  | succ n => exact next_le h n q

theorem denominator_stable (ha : Submodule.span K (a : Set R) = B)
    (hb : Submodule.span K (b : Set R) = A) : Stable a b (denominator A B) := by
  have hc : Stable a b (numerator A B) := by
    rw [numerator_eq ha hb]
    exact blocks_stable a b
  constructor
  · intro x hx q n z hz
    cases n with
    | zero =>
      have he := (Submodule.mem_bot K).mp (show z ∈ (⊥ : Submodule K R) from hz)
      rw [he, mul_zero]
      exact Submodule.zero_mem _
    | succ n => exact hc.1 x hx (q + 1) n _ hz
  · intro x hx q n z hz
    cases n with
    | zero =>
      have he := (Submodule.mem_bot K).mp (show z ∈ (⊥ : Submodule K R) from hz)
      rw [he, mul_zero]
      exact Submodule.zero_mem _
    | succ n => exact hc.2 x hx (q + 1) n _ hz

theorem numerator_chart (hx : x ∈ A) (hi : x * i = 1) (q n : ℕ) :
    i ^ (n + q) * z ∈ affinePower A B i q ↔ OnChart (numerator A B) q n x z :=
  affine_numerator hx hi q n

theorem denominator_chart (hx : x ∈ A) (hi : x * i = 1) (q n : ℕ) :
    i ^ (n + 1 + q) * z ∈ affinePower A B i (q + 1) ↔
      OnChart (denominator A B) q (n + 1) x z := by
  rw [show n + 1 + q = n + (q + 1) by omega, affine_numerator hx hi]
  unfold OnChart
  refine exists_congr fun k => ?_
  rw [show n + 1 + k = n + k + 1 by omega, denominator]

theorem overlap_chart {D : Grid K R} (hd : Stable a b D)
    (hx : x ∈ b) (hy : y ∈ b) (q n : ℕ) :
    OnOverlap D q n x y z ↔ ∃ k : ℕ, OnChart D q (n + k) x (y ^ k * z) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, k, by rwa [mul_pow, mul_assoc] at hk⟩
  · rintro ⟨k, j, hj⟩
    let m := max k j
    have h : x ^ m * (y ^ k * z) ∈ D q (n + k + m) :=
      raise_fraction hd hx (le_max_right _ _) hj
    have t : x ^ m * (y ^ m * z) ∈ D q (n + m + m) := by
      rw [mul_left_comm] at h ⊢
      rw [show n + k + m = n + m + k by omega] at h
      exact raise_fraction hd hy (n := n + m) (le_max_left _ _) h
    exact ⟨m, by rw [mul_pow, mul_assoc]; exact t⟩

/-- On the x-chart the intersection with the y-chart is obtained
by inverting y/x. This test permits zero divisors in the ambient ring. -/
theorem denominator_overlap (ha : Submodule.span K (a : Set R) = B)
    (hb : Submodule.span K (b : Set R) = A) (hx : x ∈ b) (hy : y ∈ b)
    (hi : x * i = 1) (q n : ℕ) :
    OnOverlap (denominator A B) q (n + 1) x y z ↔
      ∃ k : ℕ, (i * y) ^ k * (i ^ (n + 1 + q) * z) ∈ affinePower A B i (q + 1) := by
  have hxA : x ∈ A := by rw [← hb]; exact Submodule.subset_span hx
  rw [overlap_chart (denominator_stable ha hb) hx hy]
  refine exists_congr fun k => ?_
  rw [show n + 1 + k = n + k + 1 by omega, ← denominator_chart hxA hi,
    show n + k + 1 + q = k + (n + 1 + q) by omega, pow_add i k, mul_pow]
  rw [show i ^ k * i ^ (n + 1 + q) * (y ^ k * z) =
    i ^ k * y ^ k * (i ^ (n + 1 + q) * z) by ring]

end QHD.StacksBridge.Noether
