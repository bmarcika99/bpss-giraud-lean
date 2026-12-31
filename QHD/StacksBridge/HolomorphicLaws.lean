import QHD.StacksBridge.HolomorphicPlane

/-! # Coordinate change for holomorphic forms and exterior differentiation -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open Set Filter
open scoped Topology ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Pullback of coefficients under the derivative of a change of chart. -/
structure FormLaw (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  pull : PlaneEnd → E →ₗ[ℂ] E
  ident : ∀ a, pull (ContinuousLinearMap.id ℂ CPlane) a = a
  comp : ∀ A B a, pull A (pull B a) = pull (B.comp A) a
  smooth : ∀ {A : CPlane → PlaneEnd} {a : CPlane → E} {z : CPlane},
    ContDiffAt ℂ ∞ A z → ContDiffAt ℂ ∞ a z →
      ContDiffAt ℂ ∞ (fun w => pull (A w) (a w)) z

def functionLaw : FormLaw ℂ where
  pull _ := LinearMap.id
  ident _ := rfl
  comp _ _ _ := rfl
  smooth _ h := h

def covectorLaw : FormLaw PlaneDual where
  pull A := {
    toFun := fun a => a.comp A
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  ident _ := rfl
  comp _ _ _ := rfl
  smooth h k := k.clm_comp h

def volumeLaw : FormLaw ℂ where
  pull A := jacC A • LinearMap.id
  ident a := by
    change jacC (ContinuousLinearMap.id ℂ CPlane) * a = a
    simp [jacC, areaC, axisX, axisY]
  comp A B a := by
    change jacC A * (jacC B * a) = jacC (B.comp A) * a
    rw [jacC_comp, mul_assoc]
  smooth {A a z} h k := by
    have hx := h.clm_apply (contDiffAt_const (c := axisX))
    have hy := h.clm_apply (contDiffAt_const (c := axisY))
    exact ((hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)).mul k

def pullForm (R : FormLaw E) (g : CPlane → CPlane) (a : CPlane → E) (z : CPlane) : E :=
  R.pull (fderiv ℂ g z) (a (g z))

theorem pullForm_smooth (R : FormLaw E) {g : CPlane → CPlane} {a : CPlane → E} {z : CPlane}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℂ ∞ a (g z)) :
    ContDiffAt ℂ ∞ (pullForm R g a) z :=
  R.smooth (holo_derivative hg) (ha.comp z hg)

/-- The coordinate formulas below descend to sheaves because they are
local, complex linear on holomorphic germs, and commute with pullback. -/
structure FormOperator (R : FormLaw E) (S : FormLaw F) where
  run : (CPlane → E) → CPlane → F
  germ : ∀ {a b : CPlane → E} {z : CPlane}, a =ᶠ[𝓝 z] b → run a z = run b z
  add : ∀ {a b : CPlane → E} {z : CPlane}, ContDiffAt ℂ ∞ a z → ContDiffAt ℂ ∞ b z →
    run (a + b) z = run a z + run b z
  smul : ∀ {a : CPlane → E} {z : CPlane},
    ContDiffAt ℂ ∞ a z → ∀ t : ℂ, run (t • a) z = t • run a z
  smooth : ∀ {a : CPlane → E} {z : CPlane}, ContDiffAt ℂ ∞ a z → ContDiffAt ℂ ∞ (run a) z
  natural : ∀ {g : CPlane → CPlane} {a : CPlane → E} {z : CPlane},
    ContDiffAt ℂ ∞ g z → ContDiffAt ℂ ∞ a (g z) →
    run (pullForm R g a) z = pullForm S g (run a) z

def gradientOp : FormOperator functionLaw covectorLaw where
  run := fderiv ℂ
  germ h := h.fderiv_eq
  add ha hb := fderiv_add (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
  smul ha t := fderiv_const_smul (ha.differentiableAt (by simp)) t
  smooth h := holo_derivative h
  natural {g a z} hg ha :=
    fderiv_comp z (ha.differentiableAt (by simp)) (hg.differentiableAt (by simp))

def curlOp : FormOperator covectorLaw volumeLaw where
  run := curlC
  germ h := by unfold curlC; rw [h.fderiv_eq (𝕜 := ℂ)]
  add ha hb := by
    unfold curlC
    rw [fderiv_add (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))]
    simp only [ContinuousLinearMap.add_apply]
    ring
  smul ha t := by
    unfold curlC
    rw [fderiv_const_smul (ha.differentiableAt (by simp)) t]
    simp only [ContinuousLinearMap.smul_apply, smul_sub]
  smooth h := curlC_smooth h
  natural hg ha := curlC_pull hg ha

end QHD.StacksBridge.HodgeComparison
