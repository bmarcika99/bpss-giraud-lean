import QHD.StacksBridge.DolbeaultPlane

/-! # Real smoothness and the kernel of the first operator -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

variable {f : CPlane → E} {z : CPlane} {U : Set CPlane}

theorem bar_zero_of_grad (h : grad f z = 0) (v : CPlane) : bar v f z = 0 := by
  have hx : bar axisX f z = 0 := congrArg Prod.fst h
  have hy : bar axisY f z = 0 := congrArg Prod.snd h
  rw [bar_axes v, hx, hy, smul_zero, smul_zero, zero_add]

theorem rd_complex (h : grad f z = 0) (c : ℂ) (v : CPlane) :
    rd (c • v) f z = c • rd v f z := by
  have hi : fderiv ℝ f z (I • v) = I • fderiv ℝ f z v := by
    have hh := bar_zero_of_grad h (I • v)
    change fderiv ℝ f z (I • v) + I • fderiv ℝ f z (I • I • v) = 0 at hh
    rw [smul_smul, I_mul_I, neg_one_smul, map_neg, smul_neg,
      ← sub_eq_add_neg, sub_eq_zero] at hh
    exact hh
  have expand {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G]
      [IsScalarTower ℝ ℂ G] (w : G) : c • w = c.re • w + c.im • (I • w) := by
    rw [← IsScalarTower.algebraMap_smul ℂ c.re w, ← IsScalarTower.algebraMap_smul ℂ c.im (I • w),
      smul_smul, ← add_smul]
    exact congrArg (fun t : ℂ => t • w) (re_add_im c).symm
  unfold rd
  rw [expand v, expand (fderiv ℝ f z v), map_add, map_smul, map_smul, hi]

def complexDerivative (f : CPlane → E) (z : CPlane) : CPlane →L[ℂ] E :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (rd axisX f z) +
  (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight (rd axisY f z)

theorem complexDerivative_hasFDeriv (hf : ContDiffAt ℝ ∞ f z) (h : grad f z = 0) :
    HasFDerivAt f (complexDerivative f z) z := by
  apply hasFDerivAt_of_restrictScalars ℝ (hf.differentiableAt (by simp)).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  change v.1 • rd axisX f z + v.2 • rd axisY f z = fderiv ℝ f z v
  rw [← rd_complex h, ← rd_complex h]
  unfold rd
  rw [← map_add, axes_expand]

theorem grad_rd (v : CPlane) (hf : ContDiffAt ℝ ∞ f z)
    (h : ∀ᶠ y in 𝓝 z, grad f y = 0) : grad (rd v f) z = 0 := by
  have step (u : CPlane) : bar u (rd v f) z = 0 := by
    have he : bar u f =ᶠ[𝓝 z] (0 : CPlane → E) :=
      h.mono fun _ hy => bar_zero_of_grad hy u
    rw [bar_rd u v hf]
    simp only [rd, he.fderiv_eq (𝕜 := ℝ), fderiv_zero, Pi.zero_apply,
      ContinuousLinearMap.zero_apply]
  exact Prod.ext (step axisX) (step axisY)

/-- Induction on the differentiability order. The real directional
derivatives still solve both equations on the same open set. -/
theorem kernel_smooth_fin (hU : IsOpen U) (n : ℕ)
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (h : ∀ z ∈ U, grad f z = 0) :
    ContDiffOn ℂ n f U := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun z hz => (hf z hz).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun z hz => (complexDerivative_hasFDeriv (hf z hz) (h z hz)).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hd (v : CPlane) : ContDiffOn ℂ n (rd v f) U := by
      apply ih (fun z hz => rd_smooth v (hf z hz))
      intro z hz
      exact grad_rd v (hf z hz) (Filter.eventually_of_mem (hU.mem_nhds hz) h)
    have hc : ContDiffOn ℂ n (complexDerivative f) U :=
      ((contDiffOn_const (c := ContinuousLinearMap.fst ℂ ℂ ℂ)).smulRight (hd axisX)).add
        ((contDiffOn_const (c := ContinuousLinearMap.snd ℂ ℂ ℂ)).smulRight (hd axisY))
    exact hc.congr fun z hz => (complexDerivative_hasFDeriv (hf z hz) (h z hz)).fderiv

theorem kernel_holomorphic (hU : IsOpen U)
    (hf : ∀ z ∈ U, ContDiffAt ℝ ∞ f z) (h : ∀ z ∈ U, grad f z = 0) :
    ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun n => kernel_smooth_fin hU n hf h

end QHD.StacksBridge.HodgeComparison.Dolbeault
