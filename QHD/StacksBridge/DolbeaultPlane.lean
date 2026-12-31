import QHD.StacksBridge.HolomorphicLaws
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Module

/-! # The two coordinate derivatives of type (0,1) -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

variable {f g : CPlane → E} {z : CPlane}

def rd (v : CPlane) (f : CPlane → E) (z : CPlane) : E := fderiv ℝ f z v

/-- Twice the antiholomorphic derivative. This normalization cancels
the factor of two in polar integration. -/
def bar (v : CPlane) (f : CPlane → E) : CPlane → E :=
  rd v f + I • rd (I • v) f

def grad (f : CPlane → E) (z : CPlane) := (bar axisX f z, bar axisY f z)

def curl (a : CPlane → E × E) (z : CPlane) :=
  bar axisX (fun y => (a y).2) z - bar axisY (fun y => (a y).1) z

theorem rd_smooth (v : CPlane) (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (rd v f) z :=
  (h.fderiv_right ENat.coe_top_add_one.le).clm_apply (contDiffAt_const (c := v))

theorem bar_smooth (v : CPlane) (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (bar v f) z :=
  (rd_smooth v h).add ((rd_smooth (I • v) h).const_smul I)

theorem bar_germ (v : CPlane) (h : f =ᶠ[𝓝 z] g) : bar v f z = bar v g z := by
  simp only [bar, Pi.add_apply, Pi.smul_apply, rd, h.fderiv_eq (𝕜 := ℝ)]

theorem bar_add (v : CPlane) (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    bar v (f + g) z = bar v f z + bar v g z := by
  simp only [bar, Pi.add_apply, Pi.smul_apply, rd,
    fderiv_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    ContinuousLinearMap.add_apply, smul_add]
  abel

theorem bar_sub (v : CPlane) (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    bar v (f - g) z = bar v f z - bar v g z := by
  simp only [bar, Pi.add_apply, Pi.smul_apply, rd,
    fderiv_sub (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),
    ContinuousLinearMap.sub_apply, smul_sub]
  abel

theorem bar_scale (v : CPlane) (c : ℂ) (hf : ContDiffAt ℝ ∞ f z) :
    bar v (c • f) z = c • bar v f z := by
  change fderiv ℝ (c • f) z v + I • fderiv ℝ (c • f) z (I • v) = _
  rw [fderiv_const_smul (hf.differentiableAt (by simp)) c]
  change c • rd v f z + I • c • rd (I • v) f z =
    c • (rd v f z + I • rd (I • v) f z)
  rw [smul_add, smul_comm I c]

theorem bar_product (v : CPlane) {a : CPlane → ℂ}
    (ha : ContDiffAt ℝ ∞ a z) (hf : ContDiffAt ℝ ∞ f z) :
    bar v (fun y => a y • f y) z = a z • bar v f z + bar v a z • f z := by
  simp only [bar, Pi.add_apply, Pi.smul_apply, rd,
    fderiv_fun_smul (ha.differentiableAt (by simp)) (hf.differentiableAt (by simp)),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module

theorem rd_rd (u v : CPlane) (h : ContDiffAt ℝ ∞ f z) :
    rd u (rd v f) z = fderiv ℝ (fderiv ℝ f) z u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right ENat.coe_top_add_one.le).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ (fun _ : CPlane => v) z := differentiableAt_const _
  unfold rd
  rw [fderiv_clm_apply hd hc]
  simp

theorem rd_comm (u v : CPlane) (h : ContDiffAt ℝ ∞ f z) :
    rd u (rd v f) z = rd v (rd u f) z := by
  rw [rd_rd u v h, rd_rd v u h, h.isSymmSndFDerivAt (by simp) u v]

theorem bar_rd (u v : CPlane) (h : ContDiffAt ℝ ∞ f z) :
    bar u (rd v f) z = rd v (bar u f) z := by
  have h₁ := rd_smooth u h
  have h₂ := rd_smooth (I • u) h
  change rd u (rd v f) z + I • rd (I • u) (rd v f) z = _
  rw [rd_comm u v h, rd_comm (I • u) v h]
  change _ = fderiv ℝ (rd u f + I • rd (I • u) f) z v
  have hh : DifferentiableAt ℝ (I • rd (I • u) f) z :=
    (h₂.const_smul I).differentiableAt (by simp)
  rw [fderiv_add (h₁.differentiableAt (by simp)) hh,
    fderiv_const_smul (h₂.differentiableAt (by simp))] <;> rfl

theorem bar_comm (u v : CPlane) (h : ContDiffAt ℝ ∞ f z) :
    bar u (bar v f) z = bar v (bar u f) z := by
  change bar u (rd v f + I • rd (I • v) f) z = _
  have hh : ContDiffAt ℝ ∞ (I • rd (I • v) f) z := (rd_smooth (I • v) h).const_smul I
  rw [bar_add u (rd_smooth v h) hh,
    bar_scale u I (rd_smooth (I • v) h), bar_rd u v h, bar_rd u (I • v) h] <;> rfl

theorem curl_grad (h : ContDiffAt ℝ ∞ f z) : curl (grad f) z = 0 :=
  sub_eq_zero.mpr (bar_comm axisX axisY h)

theorem bar_add_dir (u v : CPlane) :
    bar (u + v) f z = bar u f z + bar v f z := by
  simp only [bar, Pi.add_apply, Pi.smul_apply, rd, smul_add, map_add]
  abel

theorem bar_real_dir (t : ℝ) (u : CPlane) :
    bar (t • u) f z = (t : ℂ) • bar u f z := by
  have e : ∀ a : E, (t : ℂ) • a = t • a := fun a => IsScalarTower.algebraMap_smul ℂ t a
  change fderiv ℝ f z (t • u) + I • fderiv ℝ f z (I • t • u) =
    (t : ℂ) • (fderiv ℝ f z u + I • fderiv ℝ f z (I • u))
  rw [smul_comm I t u, map_smul, map_smul, e, smul_add, smul_comm I t]

theorem bar_I_dir (u : CPlane) : bar (I • u) f z = -I • bar u f z := by
  simp only [bar, Pi.add_apply, Pi.smul_apply, rd, smul_add, smul_smul, I_mul_I,
    neg_mul, neg_neg, neg_one_smul, one_smul, map_neg, smul_neg, neg_smul]
  abel

theorem bar_smul_dir (c : ℂ) (v : CPlane) :
    bar (c • v) f z = conj c • bar v f z := by
  have hv : c • v = c.re • v + c.im • (I • v) := by
    rw [← IsScalarTower.algebraMap_smul ℂ c.re v, ← IsScalarTower.algebraMap_smul ℂ c.im (I • v),
      smul_smul, ← add_smul]
    exact congrArg (fun t : ℂ => t • v) (re_add_im c).symm
  have he : conj c = (c.re : ℂ) + (c.im : ℂ) * -I := by
    simpa only [map_add, map_mul, conj_ofReal, conj_I] using
      (congrArg (fun w : ℂ => conj w) (re_add_im c)).symm
  rw [hv, bar_add_dir, bar_real_dir, bar_real_dir, bar_I_dir, he, add_smul, mul_smul]

theorem bar_axes (v : CPlane) :
    bar v f z = conj v.1 • bar axisX f z + conj v.2 • bar axisY f z := by
  apply Eq.trans (congrArg (fun w : CPlane => bar w f z) (axes_expand v).symm)
  rw [bar_add_dir, bar_smul_dir, bar_smul_dir]

theorem bar_holomorphic (v : CPlane) (h : ContDiffAt ℂ ∞ f z) :
    bar v f z = 0 := by
  have hd := h.differentiableAt (by simp)
  change fderiv ℝ f z v + I • fderiv ℝ f z (I • v) = 0
  rw [hd.fderiv_restrictScalars ℝ]
  change fderiv ℂ f z v + I • fderiv ℂ f z (I • v) = 0
  rw [map_smul, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]

theorem bar_comp (v : CPlane) {g : CPlane → CPlane}
    (hg : ContDiffAt ℂ ∞ g z) (hf : ContDiffAt ℝ ∞ f (g z)) :
    bar v (f ∘ g) z = bar (fderiv ℂ g z v) f (g z) := by
  have dg := hg.differentiableAt (by simp)
  change fderiv ℝ (f ∘ g) z v + I • fderiv ℝ (f ∘ g) z (I • v) = _
  rw [fderiv_comp z (hf.differentiableAt (by simp)) (dg.restrictScalars ℝ),
    dg.fderiv_restrictScalars ℝ]
  change fderiv ℝ f (g z) (fderiv ℂ g z v) +
    I • fderiv ℝ f (g z) (fderiv ℂ g z (I • v)) = _
  rw [map_smul] <;> rfl

end QHD.StacksBridge.HodgeComparison.Dolbeault
