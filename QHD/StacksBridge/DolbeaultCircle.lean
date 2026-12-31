import QHD.StacksBridge.DolbeaultIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-! # Polar integration in one complex direction -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

open MeasureTheory
open scoped Interval

def period : ℝ := 2 * Real.pi
def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)
def ray (v : CPlane) (t : ℝ) : CPlane := phase t • v
def orbit (v z : CPlane) (r t : ℝ) : CPlane := z + r • ray v t

theorem phase_period : phase period = phase 0 := by
  simp [period, phase, Complex.exp_two_pi_mul_I]

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem phase_smooth : ContDiff ℝ ∞ phase :=
  (Complex.ofRealCLM.contDiff.mul (contDiff_const (c := I))).cexp

theorem phase_deriv (t : ℝ) : HasDerivAt phase (I * phase t) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  rw [mul_comm I]
  simpa only [phase, one_mul] using! (h.mul_const I).cexp

theorem ray_smooth (v : CPlane) : ContDiff ℝ ∞ (ray v) :=
  phase_smooth.smul_const v

theorem orbit_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P → CPlane} {r t : P → ℝ} (v : CPlane)
    (hz : ContDiff ℝ ∞ z) (hr : ContDiff ℝ ∞ r) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun w => orbit v (z w) (r w) (t w)) :=
  hz.add (hr.smul ((ray_smooth v).comp ht))

theorem orbit_radial (v z : CPlane) (r t : ℝ) :
    HasDerivAt (fun s => orbit v z s t) (ray v t) r := by
  simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const (ray v t)).const_add z

theorem orbit_angular (v z : CPlane) (r t : ℝ) :
    HasDerivAt (orbit v z r) (r • (I • ray v t)) t := by
  have hr : HasDerivAt (ray v) (I • ray v t) t := by
    simpa only [ray, mul_smul] using! (phase_deriv t).smul_const v
  exact (hr.const_smul r).const_add z

variable {f : CPlane → E}

def radial (v z : CPlane) (f : CPlane → E) (r t : ℝ) :=
  fderiv ℝ f (orbit v z r t) (ray v t)

def angular (v z : CPlane) (f : CPlane → E) (r t : ℝ) :=
  fderiv ℝ f (orbit v z r t) (r • (I • ray v t))

theorem radial_smooth (v z : CPlane) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => radial v z f p.1 p.2) :=
  ((hf.fderiv_right ENat.coe_top_add_one.le).comp
    (orbit_smooth v (contDiff_const (c := z)) contDiff_fst contDiff_snd)).clm_apply
      ((ray_smooth v).comp contDiff_snd)

theorem angular_smooth (v z : CPlane) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (angular v z f r) :=
  ((hf.fderiv_right ENat.coe_top_add_one.le).comp
    (orbit_smooth v (contDiff_const (c := z)) (contDiff_const (c := r)) contDiff_id)).clm_apply
      (((ray_smooth v).const_smul I).const_smul r)

theorem polar_identity (v z : CPlane) (f : CPlane → E) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    conj (phase t) • bar v f (orbit v z r t) =
      radial v z f r t + I • (r⁻¹ • angular v z f r t) := by
  rw [← bar_smul_dir]
  change radial v z f r t + I • fderiv ℝ f (orbit v z r t) (I • ray v t) = _
  unfold angular
  rw [map_smul (fderiv ℝ f (orbit v z r t)) r (I • ray v t),
    inv_smul_smul₀ hr]

variable [CompleteSpace E]

theorem angular_integral (v z : CPlane) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    (∫ t : ℝ in 0..period, angular v z f r t) = 0 := by
  have h (t : ℝ) : HasDerivAt (f ∘ orbit v z r) (angular v z f r t) t :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (orbit_angular v z r t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((angular_smooth v z hf r).continuous.intervalIntegrable _ _)]
  simp only [Function.comp_apply, orbit, ray, phase_period, sub_self]

theorem polar_inner (v z : CPlane) (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : r ≠ 0) :
    (∫ t : ℝ in 0..period, conj (phase t) • bar v f (orbit v z r t)) =
      ∫ t : ℝ in 0..period, radial v z f r t := by
  have hi : IntervalIntegrable (radial v z f r) volume 0 period :=
    ((radial_smooth v z hf).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => I • (r⁻¹ • angular v z f r t)) volume 0 period :=
    (((angular_smooth v z hf r).continuous.intervalIntegrable 0 period).smul r⁻¹).smul I
  simp_rw [polar_identity v z f hr]
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, angular_integral v z hf, smul_zero, smul_zero, add_zero]

def mean (v z : CPlane) (f : CPlane → E) (r : ℝ) :=
  ∫ t : ℝ in 0..period, f (orbit v z r t)

theorem mean_deriv (v z : CPlane) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    HasDerivAt (mean v z f) (∫ t : ℝ in 0..period, radial v z f r t) r := by
  let G : ℝ × ℝ → E := fun p => f (orbit v z p.1 p.2)
  have hg : ContDiff ℝ ∞ G :=
    hf.comp (orbit_smooth v (contDiff_const (c := z)) contDiff_fst contDiff_snd)
  have h (t : ℝ) : HasDerivAt (fun y => G (y,t)) (radial v z f r t) r :=
    (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (orbit_radial v z r t)
  have hd := (avg_hasFDeriv period hg r).differentiableAt.hasFDerivAt
  have e : fderiv ℝ (avg period G) r 1 = ∫ t : ℝ in 0..period, radial v z f r t := by
    rw [avg_apply period hg]
    apply intervalIntegral.integral_congr
    intro t _
    exact (hasFDerivAt_iff_hasDerivAt.mp (h t).differentiableAt.hasFDerivAt).unique (h t)
  rw [← e]
  exact hasFDerivAt_iff_hasDerivAt.mp hd

theorem polar_integral (v z : CPlane) (hf : ContDiff ℝ ∞ f) :
    (∫ r : ℝ in 0..1, ∫ t : ℝ in 0..period, conj (phase t) • bar v f (orbit v z r t)) =
      mean v z f 1 - period • f z := by
  have h : mean v z f 0 = period • f z := by
    simp [mean, orbit, intervalIntegral.integral_const]
  rw [← h]
  have hi : IntervalIntegrable (fun r => ∫ t : ℝ in 0..period, radial v z f r t)
      volume 0 1 :=
    (avg_smooth period (radial_smooth v z hf)).continuous.intervalIntegrable _ _
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => mean_deriv v z hf r) hi]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r hr
  rw [uIoc_of_le zero_le_one] at hr
  exact polar_inner v z hf hr.1.ne'

end QHD.StacksBridge.HodgeComparison.Dolbeault
