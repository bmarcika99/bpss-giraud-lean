import QHD.StacksBridge.PolynomialGrowthInterpolation
import QHD.StacksBridge.IntegralCoordinateBounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Clearing a fixed divisor before interpolation

At a zero of d, the slope of d²f is the slope of d times df. If f is
locally bounded the second factor tends to zero. This argument also
covers whole lines contained in the exceptional set. The multiplier
is independent of the growth exponent.
-/

noncomputable section

open Filter
open scoped Topology

namespace QHD.StacksBridge.Analytification

set_option maxHeartbeats 900000

theorem square_mul_deriv_zero {d f : ℂ → ℂ} {B : ℂ → ℝ} {a : ℂ}
    (hd : DifferentiableAt ℂ d a) (ha : d a = 0) (hB : ContinuousAt B a)
    (hf : ∀ t, ‖f t‖ ≤ B t) :
    HasDerivAt (fun t => d t ^ 2 * f t) 0 a := by
  have ht : Tendsto (fun t => d t * f t) (𝓝 a) (𝓝 0) := by
    have hu : Tendsto (fun t => ‖d t‖ * B t) (𝓝 a) (𝓝 0) := by
      have h : Tendsto (fun t => ‖d t‖ * B t) (𝓝 a) (𝓝 (‖d a‖ * B a)) :=
        (hd.continuousAt.norm.mul hB).tendsto
      rwa [ha, norm_zero, zero_mul] at h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf t) (norm_nonneg _)
  have he : slope (fun t => d t ^ 2 * f t) a = fun t => slope d a t * (d t * f t) := by
    funext t
    simp only [slope_def_module, ha, smul_eq_mul, sq, zero_mul, sub_zero, mul_assoc]
  rw [hasDerivAt_iff_tendsto_slope, he]
  simpa only [mul_zero] using hd.hasDerivAt.tendsto_slope.mul (ht.mono_left nhdsWithin_le_nhds)

variable {σ : Type} [DecidableEq σ]

theorem coordinateLine_continuous (a : σ → ℂ) (i : σ) : Continuous (coordinateLine a i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · simp only [coordinateLine, if_pos h]
    exact continuous_id
  · simp only [coordinateLine, if_neg h]
    exact continuous_const

theorem polynomial_line_differentiable (a : σ → ℂ) (i : σ) (P : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun t => MvPolynomial.eval (coordinateLine a i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const _
  | add P Q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X P j hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.fun_mul ?_
    by_cases h : j = i
    · simp only [coordinateLine, if_pos h]
      exact differentiable_id
    · simp only [coordinateLine, if_neg h]
      exact differentiable_const _

variable [Fintype σ]

theorem polynomial_eval_growth (P : MvPolynomial σ ℂ) :
    HasPowerGrowth projectionHeight (fun x => MvPolynomial.eval x P) := by
  refine growth_of_polynomial_coordinates (projectionHeight (σ := σ)) (fun _ => le_max_left _ _)
    (fun x : σ → ℂ => MvPolynomial.eval x) (RingHom.id (MvPolynomial σ ℂ)) ?_ ?_ P
  · exact fun c x => MvPolynomial.eval_C c
  · intro i x
    change ‖MvPolynomial.eval x (MvPolynomial.X i)‖ ≤ projectionHeight x
    rw [MvPolynomial.eval_X]
    exact (norm_le_pi_norm x i).trans (le_max_right _ _)

/-- The input may be defined arbitrarily on the zero set, subject to the bound. -/
theorem polynomial_after_clearing (D : MvPolynomial σ ℂ) {f : (σ → ℂ) → ℂ}
    (hg : HasPowerGrowth projectionHeight f)
    (hf : ∀ a i t, MvPolynomial.eval (coordinateLine a i t) D ≠ 0 →
      DifferentiableAt ℂ (fun u => f (coordinateLine a i u)) t) :
    ∃ P : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval x P =
      MvPolynomial.eval x D ^ 2 * f x := by
  refine polynomial_of_power_growth ?_ (power_growth_mul (power_growth_pow
    (polynomial_eval_growth D) 2) hg)
  intro a i t
  have hd := polynomial_line_differentiable a i D t
  by_cases he : MvPolynomial.eval (coordinateLine a i t) D = 0
  · obtain ⟨n, hn⟩ := hg
    have hB : Continuous (fun u => projectionHeight (coordinateLine a i u) ^ n) :=
      (continuous_const.max (coordinateLine_continuous a i).norm).pow n
    exact (square_mul_deriv_zero (f := fun u => f (coordinateLine a i u))
      hd he hB.continuousAt (fun u => hn _)).differentiableAt
  · exact (hd.pow 2).mul (hf a i t he)

end QHD.StacksBridge.Analytification
