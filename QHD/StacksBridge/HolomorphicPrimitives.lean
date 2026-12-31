import QHD.StacksBridge.HolomorphicIntegral
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # The holomorphic Poincaré lemma on a ball in the complex plane squared

In degree one integrate a closed complex covector field. In degree
two integrate the coefficient in the first variable with the second
as parameter. The resulting primitive is multiplied by the second
coordinate differential.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open Set Filter
open scoped Topology ContDiff

open Metric MeasureTheory AffineMap
open scoped Interval

variable {c z : CPlane} {r : ℝ}

theorem holo_constant_ball {f : CPlane → ℂ} (hr : 0 < r)
    (hf : ContDiffOn ℂ ∞ f (ball c r)) (hd : ∀ z ∈ ball c r, fderiv ℂ f z = 0) :
    ∀ z ∈ ball c r, f z = f c := by
  intro z hz
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball c r).isPreconnected
    (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball |>.mp hf).1
    (fun _ hx => hd _ hx) hz (mem_ball_self hr)

theorem holo_one_ball {a : CPlane → PlaneDual}
    (ha : ContDiffOn ℂ ∞ a (ball c r)) (hd : ∀ z ∈ ball c r, curlC a z = 0) :
    ∃ f : CPlane → ℂ, ContDiffOn ℂ ∞ f (ball c r) ∧
      ∀ z ∈ ball c r, fderiv ℂ f z = a z := by
  have der (z : CPlane) (hz : z ∈ ball c r) :
      HasFDerivWithinAt a ((fderiv ℂ a z).restrictScalars ℝ) (ball c r) z :=
    (((ha.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  obtain ⟨f, hf⟩ := (convex_ball c r).exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric
    der (fun z hz u _ v _ => (curlC_zero_iff a z).mp (hd z hz) u v)
  have he (z : CPlane) (hz : z ∈ ball c r) : HasFDerivAt f (a z) z :=
    (hf z hz).hasFDerivAt (isOpen_ball.mem_nhds hz)
  refine ⟨f, ?_, fun z hz => (he z hz).fderiv⟩
  apply (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mpr
  exact ⟨fun z hz => (he z hz).differentiableAt.differentiableWithinAt,
    ha.congr fun z hz => (he z hz).fderiv⟩

theorem plane_ball (z c : CPlane) (r : ℝ) :
    z ∈ ball c r ↔ z.1 ∈ ball c.1 r ∧ z.2 ∈ ball c.2 r := by
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]

def segmentPoint (a : ℂ) (p : CPlane × ℂ) : CPlane :=
  (p.2 * (p.1.1 - a) + a, p.1.2)

theorem segmentPoint_real (a : ℂ) (z : CPlane) (t : ℝ) :
    segmentPoint a (z, (t : ℂ)) = (lineMap a z.1 t, z.2) := by
  rw [lineMap_apply_module'] <;> rfl

theorem segmentPoint_mem (hr : 0 < r) (hz : z ∈ ball c r) {t : ℝ}
    (ht : t ∈ [[(0 : ℝ), 1]]) : segmentPoint c.1 (z, (t : ℂ)) ∈ ball c r := by
  rw [segmentPoint_real, plane_ball]
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨hx, hy⟩ := (plane_ball z c r).mp hz
  exact ⟨(convex_ball c.1 r).segment_subset (mem_ball_self hr) hx
    (lineMap_mem_segment ℝ c.1 z.1 ht), hy⟩

def xKernel (a : ℂ) (f : CPlane → ℂ) (p : CPlane × ℂ) : ℂ :=
  (p.1.1 - a) * f (segmentPoint a p)

def xPrimitive (a : ℂ) (f : CPlane → ℂ) := segmentAverage (xKernel a f)

theorem xPrimitive_smooth (hr : 0 < r) {f : CPlane → ℂ} (hf : ContDiffOn ℂ ∞ f (ball c r)) :
    ContDiffOn ℂ ∞ (xPrimitive c.1 f) (ball c r) := by
  unfold xPrimitive
  apply segmentAverage_smooth isOpen_ball
  intro z hz t ht
  have hs : ContDiffAt ℂ ∞ (segmentPoint c.1) (z, (t : ℂ)) := by
    unfold segmentPoint
    fun_prop
  have hd : ContDiffAt ℂ ∞ (fun p : CPlane × ℂ => p.1.1 - c.1) (z, (t : ℂ)) := by
    fun_prop
  exact hd.mul ((hf.contDiffAt (isOpen_ball.mem_nhds
    (segmentPoint_mem hr hz ht))).comp _ hs)

abbrev scalarForm := StrongDual.smulRightL ℂ ℂ ℂ (ContinuousLinearMap.id ℂ ℂ)

theorem xPrimitive_slice (a w b : ℂ) (f : CPlane → ℂ) :
    xPrimitive a f (b, w) =
      curveIntegral (fun y => scalarForm (f (y, w))) (Path.segment a b) := by
  rw [curveIntegral_segment]
  unfold xPrimitive segmentAverage
  apply intervalIntegral.integral_congr
  intro t _
  unfold xKernel
  change (b - a) * f (segmentPoint a ((b, w), (t : ℂ))) =
    scalarForm (f (lineMap a b t, w)) (b - a)
  rw [segmentPoint_real a (b, w) t]
  rfl

theorem scalar_segment_derivative {a b : ℂ} (hr : 0 < r) (hb : b ∈ ball a r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball a r)) :
    HasFDerivAt (fun y => curveIntegral (fun x => scalarForm (f x)) (Path.segment a y))
      (scalarForm (f b)) b := by
  have h (x : ℂ) (hx : x ∈ ball a r) :
      HasFDerivWithinAt (fun y => scalarForm (f y))
        ((scalarForm.comp (fderiv ℂ f x)).restrictScalars ℝ) (ball a r) x :=
    ((scalarForm.hasFDerivAt.comp x
      (hf.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  refine ((convex_ball a r).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
    h ?_ (mem_ball_self hr) hb).hasFDerivAt (isOpen_ball.mem_nhds hb)
  intro x _ u _ v _
  change v * fderiv ℂ f x u = u * fderiv ℂ f x v
  have e (w : ℂ) : fderiv ℂ f x w = w * fderiv ℂ f x 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul (fderiv ℂ f x) w (1 : ℂ)
  rw [e u, e v]
  ring

theorem xPrimitive_derivative (hr : 0 < r) {f : CPlane → ℂ}
    (hf : ContDiffOn ℂ ∞ f (ball c r)) (hz : z ∈ ball c r) :
    fderiv ℂ (xPrimitive c.1 f) z axisX = f z := by
  obtain ⟨hx, hy⟩ := (plane_ball z c r).mp hz
  have hd : DifferentiableOn ℂ (fun x => f (x, z.2)) (ball c.1 r) := by
    intro x h
    have hm := (plane_ball (x, z.2) c r).mpr ⟨h, hy⟩
    exact (((hf.contDiffAt (isOpen_ball.mem_nhds hm)).differentiableAt
      (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) x z.2)).differentiableAt.differentiableWithinAt
  have ds : HasFDerivAt (fun x => xPrimitive c.1 f (x, z.2)) (scalarForm (f z)) z.1 := by
    simp_rw [xPrimitive_slice]
    exact scalar_segment_derivative (f := fun x => f (x, z.2)) hr hx hd
  have d := (((xPrimitive_smooth hr hf).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
    (by simp)).hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℂ) z.1 z.2)
  have e := d.unique ds
  have h : fderiv ℂ (xPrimitive c.1 f) z axisX = (1 : ℂ) * f z :=
    congrArg (fun A : ℂ →L[ℂ] ℂ => A 1) e
  exact h.trans (one_mul _)

abbrev alongY := StrongDual.smulRightL ℂ CPlane ℂ (ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem holo_two_ball (hr : 0 < r) {f : CPlane → ℂ} (hf : ContDiffOn ℂ ∞ f (ball c r)) :
    ∃ a : CPlane → PlaneDual, ContDiffOn ℂ ∞ a (ball c r) ∧
      ∀ z ∈ ball c r, curlC a z = f z := by
  let g := xPrimitive c.1 f
  have hg := xPrimitive_smooth hr hf
  refine ⟨alongY ∘ g, alongY.contDiff.comp_contDiffOn hg, ?_⟩
  intro z hz
  have d : HasFDerivAt (alongY ∘ g) (alongY.comp (fderiv ℂ g z)) z :=
    alongY.hasFDerivAt.comp z
      ((hg.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  unfold curlC
  rw [d.fderiv]
  change (1 : ℂ) * fderiv ℂ g z axisX - (0 : ℂ) * fderiv ℂ g z axisY = f z
  rw [one_mul, zero_mul, sub_zero]
  exact xPrimitive_derivative hr hf hz

end QHD.StacksBridge.HodgeComparison
