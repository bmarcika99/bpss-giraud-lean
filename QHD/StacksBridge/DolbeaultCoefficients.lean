import QHD.StacksBridge.DolbeaultPlane
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Holomorphic transition matrices acting on smooth coefficients -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

def action (R : FormLaw E) (p : PlaneEnd × E) := R.pull p.1 p.2

def Regular (R : FormLaw E) : Prop := ContDiff ℂ ∞ (action R)

theorem function_regular : Regular functionLaw := contDiff_snd

theorem covector_regular : Regular covectorLaw := contDiff_snd.clm_comp contDiff_fst

theorem jac_smooth {A : CPlane → PlaneEnd} {z : CPlane} (h : ContDiffAt ℂ ∞ A z) :
    ContDiffAt ℂ ∞ (fun w => jacC (A w)) z := by
  have hx := h.clm_apply (contDiffAt_const (c := axisX))
  have hy := h.clm_apply (contDiffAt_const (c := axisY))
  exact (hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)

theorem volume_regular : Regular volumeLaw := by
  have h : ContDiff ℂ ∞ (@Prod.fst PlaneEnd ℂ) := contDiff_fst
  have hx := h.clm_apply (contDiff_const (c := axisX))
  have hy := h.clm_apply (contDiff_const (c := axisY))
  exact ((hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)).mul contDiff_snd

variable {R : FormLaw E} {z : CPlane} {A : CPlane → PlaneEnd} {a : CPlane → E}

theorem action_smooth (hR : Regular R) (hA : ContDiffAt ℂ ∞ A z)
    (ha : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (fun y => R.pull (A y) (a y)) z := by
  have h : ContDiff ℂ ∞ (action R) := hR
  exact (h.restrict_scalars ℝ).contDiffAt.comp z ((hA.restrict_scalars ℝ).prodMk ha)

theorem action_vertical (hR : Regular R) (B : PlaneEnd) (x u : E) :
    fderiv ℂ (action R) (B,x) (0,u) = R.pull B u := by
  have h : ContDiff ℂ ∞ (action R) := hR
  have step (y : E) :
      HasDerivAt (fun t : ℂ => R.pull B (y + t • u))
        (fderiv ℂ (action R) (B,y + (0 : ℂ) • u) (0,u)) 0 := by
    have d : HasDerivAt (fun t : ℂ => y + t • u) u 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const u).const_add y
    exact ((h.differentiable (by simp) _).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) B (y + (0 : ℂ) • u))).comp_hasDerivAt 0 d
  have d := step x
  simp only [zero_smul, add_zero, map_add, map_smul] at d
  have e : HasDerivAt (fun t : ℂ => R.pull B x + t • R.pull B u) (R.pull B u) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℂ)).smul_const (R.pull B u)).const_add (R.pull B x)
  exact d.unique e

theorem bar_action (hR : Regular R) (v : CPlane)
    (hA : ContDiffAt ℂ ∞ A z) (ha : ContDiffAt ℝ ∞ a z) :
    bar v (fun y => R.pull (A y) (a y)) z = R.pull (A z) (bar v a z) := by
  let p := fun y => (A y, a y)
  have dp := (hA.restrict_scalars ℝ).differentiableAt (by simp)
  have da := ha.differentiableAt (by simp)
  have d : DifferentiableAt ℝ p z := dp.prodMk da
  have h : ContDiff ℂ ∞ (action R) := hR
  have dc := h.differentiable (by simp) (p z)
  have hp : bar v p z = (0,bar v a z) := by
    change fderiv ℝ (fun y => (A y, a y)) z v +
      I • fderiv ℝ (fun y => (A y, a y)) z (I • v) = _
    rw [dp.fderiv_prodMk da]
    exact Prod.ext (bar_holomorphic v hA) rfl
  change fderiv ℝ (action R ∘ p) z v + I • fderiv ℝ (action R ∘ p) z (I • v) = _
  rw [fderiv_comp z (dc.restrictScalars ℝ) d, dc.fderiv_restrictScalars ℝ]
  change fderiv ℂ (action R) (p z) (rd v p z) +
    I • fderiv ℂ (action R) (p z) (rd (I • v) p z) = _
  rw [← map_smul, ← map_add]
  change fderiv ℂ (action R) (A z,a z) (bar v p z) = _
  rw [hp, action_vertical hR]

theorem bar_pull (hR : Regular R) (v : CPlane) {g : CPlane → CPlane}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℝ ∞ a (g z)) :
    bar v (pullForm R g a) z =
      R.pull (fderiv ℂ g z) (bar (fderiv ℂ g z v) a (g z)) := by
  have hs : ContDiffAt ℝ ∞ (a ∘ g) z := ha.comp z (hg.restrict_scalars ℝ)
  exact (bar_action hR v (holo_derivative hg) hs).trans
    (congrArg (R.pull (fderiv ℂ g z)) (bar_comp v hg ha))

end QHD.StacksBridge.HodgeComparison.Dolbeault
