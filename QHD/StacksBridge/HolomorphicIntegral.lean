import QHD.StacksBridge.HolomorphicPlane
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # Integration of a holomorphic family on a real segment

Complex differentiability in the parameters is preserved under
integration. At each step the new integrand is the derivative in
the first factor. It is defined on the same neighbourhood of each
point of the segment as the old one.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open Set Filter
open scoped Topology ContDiff

open MeasureTheory
open scoped Interval

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℂ ℝ F] [CompleteSpace F] {U : Set CPlane}

def segmentAverage (G : CPlane × ℂ → F) (z : CPlane) : F :=
  ∫ t : ℝ in 0..1, G (z, (t : ℂ))

def parameterDiff (G : CPlane × ℂ → F) (p : CPlane × ℂ) : CPlane →L[ℂ] F :=
  (fderiv ℂ G p).comp (ContinuousLinearMap.inl ℂ CPlane ℂ)

theorem parameterDiff_smooth {G : CPlane × ℂ → F} {p : CPlane × ℂ}
    (h : ContDiffAt ℂ ∞ G p) : ContDiffAt ℂ ∞ (parameterDiff G) p :=
  (holo_derivative h).clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℂ CPlane ℂ))

theorem parameterDiff_hasDeriv {G : CPlane × ℂ → F} {z : CPlane} {w : ℂ}
    (h : ContDiffAt ℂ ∞ G (z, w)) :
    HasFDerivAt (fun y => G (y, w)) (parameterDiff G (z, w)) z :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) z w)

theorem segmentAverage_hasDeriv (hU : IsOpen U) {G : CPlane × ℂ → F}
    (h : ∀ z ∈ U, ∀ t : ℝ, t ∈ [[(0 : ℝ), 1]] → ContDiffAt ℂ ∞ G (z, (t : ℂ)))
    {z : CPlane} (hz : z ∈ U) :
    HasFDerivAt (segmentAverage G) (segmentAverage (parameterDiff G) z) z := by
  let f : CPlane → ℝ → F := fun y t => G (y, (t : ℂ))
  let s := U ×ˢ [[(0 : ℝ), 1]]
  have pair : Continuous (fun p : CPlane × ℝ => (p.1, (p.2 : ℂ))) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hc : ContinuousOn f.uncurry s := by
    intro p hp
    exact ((h p.1 hp.1 p.2 hp.2).continuousAt.comp_of_eq
      pair.continuousAt rfl).continuousWithinAt
  have hd : ∀ t ∈ [[(0 : ℝ), 1]], DifferentiableOn ℂ (fun y => f y t) U :=
    fun t ht y hy => (parameterDiff_hasDeriv (h y hy t ht)).differentiableAt.differentiableWithinAt
  have he (y : CPlane) (hy : y ∈ U) (t : ℝ) (ht : t ∈ [[(0 : ℝ), 1]]) :
      fderiv ℂ (fun v => f v t) y = parameterDiff G (y, (t : ℂ)) :=
    (parameterDiff_hasDeriv (h y hy t ht)).fderiv
  have hc' : ContinuousOn (fun p : CPlane × ℝ => fderiv ℂ (fun y => f y p.2) p.1) s := by
    have hc₀ : ContinuousOn (fun p : CPlane × ℝ => parameterDiff G (p.1, (p.2 : ℂ))) s :=
      fun p hp => ((parameterDiff_smooth (h p.1 hp.1 p.2 hp.2)).continuousAt.comp_of_eq
        pair.continuousAt rfl).continuousWithinAt
    exact hc₀.congr (fun p hp => he p.1 hp.1 p.2 hp.2)
  have d := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (𝕜 := ℂ) (μ := volume) (f := f) (a := 0) (b := 1) (hU.mem_nhds hz) hc hd hc'
  have e : (∫ t : ℝ in 0..1, fderiv ℂ (fun y => f y t) z) =
      segmentAverage (parameterDiff G) z :=
    intervalIntegral.integral_congr (he z hz)
  rw [e] at d
  exact d

theorem segmentAverage_smooth_fin (hU : IsOpen U) (n : ℕ) {G : CPlane × ℂ → F}
    (h : ∀ z ∈ U, ∀ t : ℝ, t ∈ [[(0 : ℝ), 1]] → ContDiffAt ℂ ∞ G (z, (t : ℂ))) :
    ContDiffOn ℂ n (segmentAverage G) U := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (segmentAverage_hasDeriv hU h hz).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun z hz => (segmentAverage_hasDeriv hU h hz).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have d := ih (F := CPlane →L[ℂ] F) (G := parameterDiff G)
      (fun z hz t ht => parameterDiff_smooth (h z hz t ht))
    exact d.congr fun z hz => (segmentAverage_hasDeriv hU h hz).fderiv

theorem segmentAverage_smooth (hU : IsOpen U) {G : CPlane × ℂ → F}
    (h : ∀ z ∈ U, ∀ t : ℝ, t ∈ [[(0 : ℝ), 1]] → ContDiffAt ℂ ∞ G (z, (t : ℂ))) :
    ContDiffOn ℂ ∞ (segmentAverage G) U :=
  contDiffOn_infty.mpr fun n => segmentAverage_smooth_fin hU n h

end QHD.StacksBridge.HodgeComparison
