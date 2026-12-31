import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum

/-! # Power growth relative to a height at least two -/

noncomputable section

namespace QHD.StacksBridge.Analytification

/-- A fixed height, independent of the function to be estimated. -/
def projectionHeight {σ : Type} [Fintype σ] (x : σ → ℂ) : ℝ := max 2 ‖x‖

def HasPowerGrowth {ι : Type} (H : ι → ℝ) (g : ι → ℂ) : Prop :=
  ∃ n : ℕ, ∀ x, ‖g x‖ ≤ H x ^ n

theorem power_bound_add {a b : ℂ} {r : ℝ} {m n : ℕ} (hr : 2 ≤ r)
    (ha : ‖a‖ ≤ r ^ m) (hb : ‖b‖ ≤ r ^ n) :
    ‖a + b‖ ≤ r ^ (max m n + 1) := by
  have hr₁ : 1 ≤ r := le_trans (by norm_num : (1 : ℝ) ≤ 2) hr
  have h₁ := ha.trans (pow_le_pow_right₀ hr₁ (le_max_left m n))
  have h₂ := hb.trans (pow_le_pow_right₀ hr₁ (le_max_right m n))
  refine (norm_add_le a b).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← mul_two, pow_succ]
  exact mul_le_mul_of_nonneg_left hr (pow_nonneg (zero_le_one.trans hr₁) _)

theorem power_bound_mul {a b : ℂ} {r : ℝ} {m n : ℕ}
    (ha : ‖a‖ ≤ r ^ m) (hb : ‖b‖ ≤ r ^ n) : ‖a * b‖ ≤ r ^ (m + n) := by
  rw [norm_mul, pow_add]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem power_growth_mul {ι : Type} {H : ι → ℝ} {a b : ι → ℂ}
    (ha : HasPowerGrowth H a) (hb : HasPowerGrowth H b) :
    HasPowerGrowth H (fun x => a x * b x) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  exact ⟨m + n, fun x => power_bound_mul (hm x) (hn x)⟩

theorem power_growth_pow {ι : Type} {H : ι → ℝ} {a : ι → ℂ}
    (ha : HasPowerGrowth H a) (k : ℕ) :
    HasPowerGrowth H (fun x => a x ^ k) := by
  obtain ⟨m, hm⟩ := ha
  refine ⟨m * k, fun x => ?_⟩
  rw [norm_pow, pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (hm x) k

end QHD.StacksBridge.Analytification
