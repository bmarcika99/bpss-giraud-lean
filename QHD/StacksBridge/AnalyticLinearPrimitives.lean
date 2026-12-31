import QHD.StacksBridge.AnalyticBoundedPrimitives
import QHD.StacksBridge.DolbeaultPrimitives
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The disk transform as a linear operator on smooth families -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

open Set Filter Complex Metric MeasureTheory
open scoped Topology ContDiff ComplexConjugate Interval

variable {X : Type} [AddCommGroup X] [Module ℂ X]
    {z : CPlane} {r M : ℝ} {P : X → Prop}

theorem avg_add_smooth {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (b : ℝ) {f g : A × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    avg b (f + g) = avg b f + avg b g := by
  funext u
  have ha : Continuous (fun t : ℝ => f (u,t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun t : ℝ => g (u,t)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_add (ha.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

theorem avg_scale {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (b : ℝ) (c : ℂ) (f : A × ℝ → ℂ) :
    avg b (c • f) = c • avg b f := by
  funext u
  change (∫ t : ℝ in 0..b, c • f (u,t)) = c • ∫ t : ℝ in 0..b, f (u,t)
  rw [intervalIntegral.integral_smul]

def diskFamily (v : CPlane) (a : X →ₗ[ℂ] (CPlane → ℂ))
    (h : ∀ x, ContDiff ℝ ∞ (a x)) : X →ₗ[ℂ] (CPlane → ℂ) where
  toFun x := diskPrimitive v (a x)
  map_add' x y := by
    have e : kernelIntegrand v (a x + a y) = kernelIntegrand v (a x) + kernelIntegrand v (a y) :=
      funext fun _ => smul_add _ _ _
    unfold diskPrimitive disk
    rw [map_add,e,avg_add_smooth period (kernel_smooth v (h x)) (kernel_smooth v (h y)),
      avg_add_smooth 1 (avg_smooth period (kernel_smooth v (h x)))
        (avg_smooth period (kernel_smooth v (h y))),smul_add]
  map_smul' c x := by
    have e : kernelIntegrand v (c • a x) = c • kernelIntegrand v (a x) := by
      funext p
      simp only [kernelIntegrand, Pi.smul_apply, smul_eq_mul]
      ring
    change diskPrimitive v (a (c • x)) = c • diskPrimitive v (a x)
    unfold diskPrimitive disk
    rw [map_smul,e,avg_scale,avg_scale,smul_comm]

def timesFamily {E : Type} [AddCommGroup E] [Module ℂ E] (g : CPlane → ℂ)
    (a : X →ₗ[ℂ] (CPlane → E)) : X →ₗ[ℂ] (CPlane → E) where
  toFun x w := g w • a x w
  map_add' x y := by
    funext w
    simp only [map_add,Pi.add_apply,smul_add]
  map_smul' c x := by
    funext w
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

def pairFamily (χ : CPlane → ℂ) (a b : X →ₗ[ℂ] (CPlane → ℂ))
    (hc : ContDiff ℝ ∞ χ) (ha : ∀ x, ContDiff ℝ ∞ (a x)) (hb : ∀ x, ContDiff ℝ ∞ (b x)) :
    X →ₗ[ℂ] (CPlane → ℂ) :=
  diskFamily axisY (timesFamily χ b + timesFamily (bar axisY χ) (diskFamily axisX a ha))
    (fun x => pairIntegrand_smooth hc (ha x) (hb x))

def trim (b : ContDiffBump z) (f : X →ₗ[ℂ] (CPlane → ℂ)) :=
  timesFamily (fun w => (b w : ℂ)) f

theorem trim_smooth {b : ContDiffBump z} (hr : b.rOut < r)
    {f : X →ₗ[ℂ] (CPlane → ℂ)}
    (hf : ∀ x, ∀ w ∈ ball z r, ContDiffAt ℝ ∞ (f x) w) (x : X) :
    ContDiff ℝ ∞ (trim b f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  by_cases hw : dist w z < r
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w b.contDiffAt).smul (hf x w hw)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    have ho : IsOpen {v : CPlane | b.rOut < dist v z} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    filter_upwards [ho.mem_nhds (show w ∈ {v | b.rOut < dist v z} from
      hr.trans_le (le_of_not_gt hw))] with v hv
    change (b v : ℂ) • f x v = 0
    rw [b.zero_of_le_dist (le_of_lt (show b.rOut < dist v z from hv)),ofReal_zero,zero_smul]

theorem trim_germ {b : ContDiffBump z} {w : CPlane} (h : w ∈ ball z b.rIn)
    (f : X →ₗ[ℂ] (CPlane → ℂ)) (x : X) : trim b f x =ᶠ[𝓝 w] f x := by
  filter_upwards [b.eventuallyEq_one_of_mem_ball h] with v hv
  change (b v : ℂ) • f x v = f x v
  rw [show b v = 1 from hv,ofReal_one,one_smul]

theorem trim_bound {b : ContDiffBump z} (hr : b.rOut < r)
    {f : X →ₗ[ℂ] (CPlane → ℂ)} (hm : 0 ≤ M)
    (h : ∀ x, P x → ∀ w ∈ ball z r, ‖f x w‖ ≤ M)
    {x : X} (hx : P x) (w : CPlane) : ‖trim b f x w‖ ≤ M := by
  change ‖(b w : ℂ) • f x w‖ ≤ M
  by_cases e : dist w z < r
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact (mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)).trans (by rw [one_mul]; exact h x hx w e)
  · rw [b.zero_of_le_dist (hr.le.trans (le_of_not_gt e)),ofReal_zero,zero_smul,norm_zero]
    exact hm

theorem trim_boundary {b : ContDiffBump z} (hb : b.rOut < 1 / 2)
    (f : X →ₗ[ℂ] (CPlane → ℂ)) (x : X) {w : CPlane} (h : dist w.1 z.1 < 1 / 2) (t : ℝ) :
    trim b f x (orbit axisX w 1 t) = 0 := by
  let v := orbit axisX w 1 t
  have e : dist v.1 w.1 = 1 := by simp [v,orbit,ray,axisX,dist_eq_norm,phase_norm]
  have h₁ := dist_triangle v.1 z.1 w.1
  rw [e,dist_comm z.1 w.1] at h₁
  have h₂ : b.rOut ≤ dist v z := by
    rw [Prod.dist_eq]
    exact le_max_of_le_left (by linarith)
  change (b v : ℂ) • f x v = 0
  rw [b.zero_of_le_dist h₂,ofReal_zero,zero_smul]

end QHD.StacksBridge.HodgeComparison.Dolbeault
