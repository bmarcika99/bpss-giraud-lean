import QHD.StacksBridge.DolbeaultPlane
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Differentiating a real smooth family on a fixed interval -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : P × ℝ → F}

def avg (b : ℝ) (G : P × ℝ → F) (z : P) := ∫ t : ℝ in 0..b, G (z,t)

def sliceDerivative (G : P × ℝ → F) (p : P × ℝ) : P →L[ℝ] F :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ P ℝ)

theorem par_smooth (h : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (sliceDerivative G) :=
  (h.fderiv_right ENat.coe_top_add_one.le).clm_comp
    (contDiff_const (c := ContinuousLinearMap.inl ℝ P ℝ))

theorem par_eq (h : ContDiff ℝ ∞ G) (z : P) (t : ℝ) :
    fderiv ℝ (fun y => G (y,t)) z = sliceDerivative G (z,t) :=
  ((h.differentiable (by simp) (z,t)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z t)).fderiv

theorem avg_hasFDeriv (b : ℝ) (h : ContDiff ℝ ∞ G) (z : P) :
    HasFDerivAt (avg b G) (avg b (sliceDerivative G) z) z := by
  let f : P → ℝ → F := fun y t => G (y,t)
  have hc : ContinuousOn f.uncurry (univ ×ˢ [[(0 : ℝ),b]]) := h.continuous.continuousOn
  have hd : ∀ t ∈ [[(0 : ℝ),b]], DifferentiableOn ℝ (fun y => f y t) univ :=
    fun t _ y _ => ((h.differentiable (by simp) (y,t)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).differentiableAt.differentiableWithinAt
  have hc' : ContinuousOn (fun p : P × ℝ => fderiv ℝ (fun y => f y p.2) p.1)
      (univ ×ˢ [[(0 : ℝ),b]]) :=
    (par_smooth h).continuous.continuousOn.congr fun p _ => par_eq h p.1 p.2
  have d := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℝ) (μ := volume) (f := f) (a := 0) (b := b) (x₀ := z) univ_mem hc hd hc'
  have e : (∫ t : ℝ in 0..b, fderiv ℝ (fun y => f y t) z) = avg b (sliceDerivative G) z :=
    intervalIntegral.integral_congr fun t _ => par_eq h z t
  rw [e] at d
  exact d

theorem avg_smooth_fin (b : ℝ) (n : ℕ) (h : ContDiff ℝ ∞ G) :
    ContDiff ℝ n (avg b G) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (avg_hasFDeriv b h z).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (avg_hasFDeriv b h z).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (avg b G) = avg b (sliceDerivative G) from
      funext fun z => (avg_hasFDeriv b h z).fderiv]
    exact ih (F := P →L[ℝ] F) (G := sliceDerivative G) (par_smooth h)

theorem avg_smooth (b : ℝ) (h : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (avg b G) :=
  contDiff_infty.mpr fun n => avg_smooth_fin b n h

theorem par_integrable (b : ℝ) (h : ContDiff ℝ ∞ G) (z v : P) :
    IntervalIntegrable (fun t => fderiv ℝ (fun y => G (y,t)) z v) volume 0 b := by
  simp_rw [par_eq h]
  exact ((ContinuousLinearMap.apply ℝ F v).continuous.comp
    ((par_smooth h).continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _

theorem avg_apply (b : ℝ) (h : ContDiff ℝ ∞ G) (z v : P) :
    fderiv ℝ (avg b G) z v = ∫ t : ℝ in 0..b, fderiv ℝ (fun y => G (y,t)) z v := by
  have hi : IntervalIntegrable (fun t => sliceDerivative G (z,t)) volume 0 b :=
    ((par_smooth h).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [(avg_hasFDeriv b h z).fderiv]
  simp_rw [par_eq h]
  exact ContinuousLinearMap.intervalIntegral_apply hi v

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [SMulCommClass ℂ ℝ F] [SMulCommClass ℝ ℂ F]

theorem bar_avg {H : CPlane × ℝ → F} (b : ℝ) (h : ContDiff ℝ ∞ H) (z v : CPlane) :
    bar v (avg b H) z = ∫ t : ℝ in 0..b, bar v (fun y => H (y,t)) z := by
  have hi := par_integrable b h z v
  have hj : IntervalIntegrable (fun t => Complex.I • fderiv ℝ (fun y => H (y,t)) z (Complex.I • v)) volume 0 b :=
    (par_integrable b h z (Complex.I • v)).smul Complex.I
  simp only [bar, Pi.add_apply, Pi.smul_apply, rd, avg_apply b h]
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_smul]

end QHD.StacksBridge.HodgeComparison.Dolbeault
