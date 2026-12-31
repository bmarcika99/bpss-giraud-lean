import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Holomorphic forms in two complex coordinates

Use complex Fréchet derivatives throughout. The coefficient of a
two-form is its value on the ordered coordinate vectors.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open Set Filter
open scoped Topology ContDiff

abbrev CPlane := ℂ × ℂ
abbrev PlaneDual := CPlane →L[ℂ] ℂ
abbrev PlaneEnd := CPlane →L[ℂ] CPlane

def axisX : CPlane := (1, 0)
def axisY : CPlane := (0, 1)

def areaC (u v : CPlane) : ℂ := u.1 * v.2 - u.2 * v.1

def jacC (A : PlaneEnd) : ℂ := areaC (A axisX) (A axisY)

theorem axes_expand (u : CPlane) : u.1 • axisX + u.2 • axisY = u := by
  ext <;> simp [axisX, axisY]

theorem areaC_map (A : PlaneEnd) (u v : CPlane) :
    areaC (A u) (A v) = areaC u v * jacC A := by
  have e (w : CPlane) : A w = w.1 • A axisX + w.2 • A axisY := by
    rw [← map_smul, ← map_smul, ← map_add, axes_expand]
  rw [e u, e v]
  simp [jacC, areaC] <;> ring

theorem jacC_comp (A B : PlaneEnd) : jacC (B.comp A) = jacC A * jacC B :=
  areaC_map B (A axisX) (A axisY)

theorem skew_value (B : CPlane →L[ℂ] PlaneDual) (u v : CPlane) :
    B u v - B v u = areaC u v * (B axisX axisY - B axisY axisX) := by
  have e (w : CPlane) (φ : PlaneDual) :
      φ w = w.1 * φ axisX + w.2 * φ axisY := by
    calc
      _ = φ (w.1 • axisX + w.2 • axisY) := congrArg φ (axes_expand w).symm
      _ = _ := by rw [map_add, map_smul, map_smul] <;> rfl
  have e' (w y : CPlane) : B w y = w.1 * B axisX y + w.2 * B axisY y := by
    exact e w (B.flip y)
  rw [e' u v, e' v u, e v (B axisX), e v (B axisY), e u (B axisX), e u (B axisY)]
  unfold areaC
  ring

def curlC (a : CPlane → PlaneDual) (z : CPlane) : ℂ :=
  fderiv ℂ a z axisX axisY - fderiv ℂ a z axisY axisX

theorem curlC_zero_iff (a : CPlane → PlaneDual) (z : CPlane) :
    curlC a z = 0 ↔ ∀ u v, fderiv ℂ a z u v = fderiv ℂ a z v u := by
  constructor
  · intro h u v
    apply sub_eq_zero.mp
    rw [skew_value, show fderiv ℂ a z axisX axisY - fderiv ℂ a z axisY axisX = 0 from h,
      mul_zero]
  · intro h
    exact sub_eq_zero.mpr (h _ _)

theorem curlC_gradient {f : CPlane → ℂ} {z : CPlane} (h : ContDiffAt ℂ ∞ f z) :
    curlC (fderiv ℂ f) z = 0 :=
  (curlC_zero_iff _ _).mpr (h.isSymmSndFDerivAt (by simp))

theorem holo_derivative {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x : E}
    (h : ContDiffAt ℂ ∞ f x) : ContDiffAt ℂ ∞ (fderiv ℂ f) x :=
  h.fderiv_right ENat.coe_top_add_one.le

theorem curlC_smooth {a : CPlane → PlaneDual} {z : CPlane}
    (h : ContDiffAt ℂ ∞ a z) : ContDiffAt ℂ ∞ (curlC a) z :=
  (((holo_derivative h).clm_apply (contDiffAt_const (c := axisX))).clm_apply
    (contDiffAt_const (c := axisY))).sub
      (((holo_derivative h).clm_apply (contDiffAt_const (c := axisY))).clm_apply
        (contDiffAt_const (c := axisX)))

/-- The terms containing the second derivative of the coordinate
change cancel by symmetry. -/
theorem curlC_pull {g : CPlane → CPlane} {a : CPlane → PlaneDual} {z : CPlane}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℂ ∞ a (g z)) :
    curlC (fun y => (a (g y)).comp (fderiv ℂ g y)) z =
      jacC (fderiv ℂ g z) * curlC a (g z) := by
  have dg := hg.differentiableAt (by simp)
  have da := ha.differentiableAt (by simp)
  have ddg := (holo_derivative hg).differentiableAt (by simp)
  have step (u v : CPlane) :
      fderiv ℂ (fun y => (a (g y)).comp (fderiv ℂ g y)) z u v =
        a (g z) (fderiv ℂ (fderiv ℂ g) z u v) +
          fderiv ℂ a (g z) (fderiv ℂ g z u) (fderiv ℂ g z v) := by
    change fderiv ℂ (fun y => ((a ∘ g) y).comp (fderiv ℂ g y)) z u v = _
    rw [fderiv_clm_comp (da.comp z dg) ddg, fderiv_comp z da dg] <;> rfl
  have hs := hg.isSymmSndFDerivAt (by simp) axisX axisY
  unfold curlC
  rw [step, step, hs, add_sub_add_left_eq_sub]
  exact skew_value (fderiv ℂ a (g z)) _ _

end QHD.StacksBridge.HodgeComparison
