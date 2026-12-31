import QHD.StacksBridge.DolbeaultLaws

/-! # The two differential operators commute with changes of holomorphic chart -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

variable {R : FormLaw E} {g : CPlane → CPlane} {z : CPlane}

theorem bar_conj {b : CPlane → ℂ} (h : ContDiffAt ℂ ∞ b z) (v : CPlane) :
    bar v (fun y => conj (b y)) z = 2 * conj (fderiv ℂ b z v) := by
  let L := conjCLE.toContinuousLinearMap
  have d := h.differentiableAt (by simp)
  have he (u : CPlane) : fderiv ℝ (L ∘ b) z u = conj (fderiv ℂ b z u) := by
    rw [L.fderiv_comp_left (d.restrictScalars ℝ), d.fderiv_restrictScalars ℝ] <;> rfl
  change fderiv ℝ (L ∘ b) z v + I * fderiv ℝ (L ∘ b) z (I • v) = _
  rw [he, he, map_smul, smul_eq_mul, map_mul, conj_I, ← mul_assoc, mul_neg,
    I_mul_I, neg_neg, one_mul, two_mul]

def weight (g : CPlane → CPlane) (l : PlaneDual) (u : CPlane) (y : CPlane) : ℂ :=
  conj (l (fderiv ℂ g y u))

theorem weight_smooth (hg : ContDiffAt ℂ ∞ g z) (l : PlaneDual) (v : CPlane) :
    ContDiffAt ℝ ∞ (weight g l v) z :=
  conj_smooth (l.contDiff.contDiffAt.comp z
    ((holo_derivative hg).clm_apply (contDiffAt_const (c := v))))

theorem weight_derivative (hg : ContDiffAt ℂ ∞ g z) (l : PlaneDual) (v u : CPlane) :
    bar v (weight g l u) z = 2 * conj (l (fderiv ℂ (fderiv ℂ g) z v u)) := by
  let b := fun y => fderiv ℂ g y u
  have hb : ContDiffAt ℂ ∞ b z := (holo_derivative hg).clm_apply contDiffAt_const
  have h : ContDiffAt ℂ ∞ (l ∘ b) z := l.contDiff.contDiffAt.comp z hb
  have he : fderiv ℂ b z v = fderiv ℂ (fderiv ℂ g) z v u := by
    have hc : DifferentiableAt ℂ (fun _ : CPlane => u) z := differentiableAt_const _
    unfold b
    rw [fderiv_clm_apply ((holo_derivative hg).differentiableAt (by simp)) hc]
    simp
  exact (bar_conj h v).trans (by
    rw [l.fderiv_comp_left (hb.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, he])

theorem weight_symm (hg : ContDiffAt ℂ ∞ g z) (l : PlaneDual) (v u : CPlane) :
    bar v (weight g l u) z = bar u (weight g l v) z := by
  rw [weight_derivative hg, weight_derivative hg, hg.isSymmSndFDerivAt (by simp) v u]

theorem grad_pull (hR : Regular R) {a : CPlane → E}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℝ ∞ a (g z)) :
    grad (pullSmooth (law0 hR) g a) z = pullSmooth (law1 hR) g (grad a) z := by
  have step (v : CPlane) : bar v (pullForm R g a) z =
      slope R (fderiv ℂ g z) (grad a (g z)) v := by
    rw [bar_pull hR v hg ha, bar_axes, map_add, map_smul, map_smul] <;> rfl
  exact Prod.ext (step axisX) (step axisY)

def component (R : FormLaw E) (g : CPlane → CPlane) (a : CPlane → E × E)
    (u : CPlane) (y : CPlane) := slope R (fderiv ℂ g y) (a (g y)) u

theorem component_derivative (hR : Regular R) {a : CPlane → E × E}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℝ ∞ a (g z)) (v u : CPlane) :
    bar v (component R g a u) z =
      (conj (fderiv ℂ g z u).1 • R.pull (fderiv ℂ g z)
        (bar (fderiv ℂ g z v) (fun y => (a y).1) (g z)) +
      bar v (weight g (ContinuousLinearMap.fst ℂ ℂ ℂ) u) z •
        R.pull (fderiv ℂ g z) (a (g z)).1) +
      (conj (fderiv ℂ g z u).2 • R.pull (fderiv ℂ g z)
        (bar (fderiv ℂ g z v) (fun y => (a y).2) (g z)) +
      bar v (weight g (ContinuousLinearMap.snd ℂ ℂ ℂ) u) z •
        R.pull (fderiv ℂ g z) (a (g z)).2) := by
  let x := weight g (ContinuousLinearMap.fst ℂ ℂ ℂ) u
  let y := weight g (ContinuousLinearMap.snd ℂ ℂ ℂ) u
  let p := pullForm R g (fun w => (a w).1)
  let q := pullForm R g (fun w => (a w).2)
  have hx : ContDiffAt ℝ ∞ x z := weight_smooth hg _ _
  have hy : ContDiffAt ℝ ∞ y z := weight_smooth hg _ _
  have hp : ContDiffAt ℝ ∞ p z := pullSmooth_smooth (law0 hR) hg ha.fst
  have hq : ContDiffAt ℝ ∞ q z := pullSmooth_smooth (law0 hR) hg ha.snd
  have xp : ContDiffAt ℝ ∞ (fun w => x w • p w) z := hx.smul hp
  have yq : ContDiffAt ℝ ∞ (fun w => y w • q w) z := hy.smul hq
  change bar v ((fun w => x w • p w) + (fun w => y w • q w)) z = _
  rw [bar_add v xp yq, bar_product v hx hp, bar_product v hy hq]
  unfold p q
  rw [bar_pull hR v hg ha.fst, bar_pull hR v hg ha.snd] <;> rfl

theorem curl_pull (hR : Regular R) {a : CPlane → E × E}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℝ ∞ a (g z)) :
    curl (pullSmooth (law1 hR) g a) z = pullSmooth (law2 hR) g (curl a) z := by
  change bar axisX (component R g a axisY) z - bar axisY (component R g a axisX) z =
    conj (jacC (fderiv ℂ g z)) • R.pull (fderiv ℂ g z) (curl a (g z))
  rw [component_derivative hR hg ha, component_derivative hR hg ha,
    weight_symm hg (ContinuousLinearMap.fst ℂ ℂ ℂ) axisX axisY,
    weight_symm hg (ContinuousLinearMap.snd ℂ ℂ ℂ) axisX axisY]
  simp only [bar_axes (fderiv ℂ g z axisX), bar_axes (fderiv ℂ g z axisY),
    curl, jacC, areaC, map_sub, map_mul, map_smul, map_add]
  module

def firstOp (hR : Regular R) : SmoothOperator (law0 hR) (law1 hR) where
  run := grad
  germ h := Prod.ext (bar_germ axisX h) (bar_germ axisY h)
  add ha hb := Prod.ext (bar_add axisX ha hb) (bar_add axisY ha hb)
  smul ha c := Prod.ext (bar_scale axisX c ha) (bar_scale axisY c ha)
  smooth h := (bar_smooth axisX h).prodMk (bar_smooth axisY h)
  natural hg ha := grad_pull hR hg ha

def lastOp (hR : Regular R) : SmoothOperator (law1 hR) (law2 hR) where
  run := curl
  germ {a b z} h := by
    have h₁ : (fun y => (a y).1) =ᶠ[𝓝 z] (fun y => (b y).1) :=
      h.mono fun _ hy => congrArg Prod.fst hy
    have h₂ : (fun y => (a y).2) =ᶠ[𝓝 z] (fun y => (b y).2) :=
      h.mono fun _ hy => congrArg Prod.snd hy
    exact congrArg₂ (· - ·) (bar_germ axisX h₂) (bar_germ axisY h₁)
  add {a b z} ha hb := by
    change bar axisX ((fun y => (a y).2) + (fun y => (b y).2)) z -
      bar axisY ((fun y => (a y).1) + (fun y => (b y).1)) z = _
    rw [bar_add axisX ha.snd hb.snd, bar_add axisY ha.fst hb.fst]
    unfold curl
    abel
  smul {a z} ha t := by
    change bar axisX (t • (fun y => (a y).2)) z - bar axisY (t • (fun y => (a y).1)) z = _
    rw [bar_scale axisX t ha.snd, bar_scale axisY t ha.fst, ← smul_sub] <;> rfl
  smooth h := (bar_smooth axisX h.snd).sub (bar_smooth axisY h.fst)
  natural hg ha := curl_pull hR hg ha

end QHD.StacksBridge.HodgeComparison.Dolbeault
