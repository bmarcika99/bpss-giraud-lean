import QHD.StacksBridge.DolbeaultCircle

/-! # The local solution operator and transverse differentiation -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

variable [CompleteSpace E] {f : CPlane → E}

def kernelIntegrand (v : CPlane) (f : CPlane → E) (p : (CPlane × ℝ) × ℝ) : E :=
  conj (phase p.2) • f (orbit v p.1.1 p.1.2 p.2)

def disk (v : CPlane) (f : CPlane → E) : CPlane → E :=
  avg 1 (avg period (kernelIntegrand v f))

def diskPrimitive (v : CPlane) (f : CPlane → E) := (-(period : ℂ)⁻¹) • disk v f

theorem kernel_smooth (v : CPlane) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (kernelIntegrand v f) :=
  (conjCLE.toContinuousLinearMap.contDiff.comp
    (phase_smooth.comp contDiff_snd)).smul
      (hf.comp (orbit_smooth v contDiff_fst.fst contDiff_fst.snd contDiff_snd))

theorem disk_smooth (v : CPlane) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (disk v f) :=
  avg_smooth 1 (avg_smooth period (kernel_smooth v hf))

theorem solve_smooth (v : CPlane) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (diskPrimitive v f) :=
  (disk_smooth v hf).const_smul (-(period : ℂ)⁻¹)

theorem bar_translate (u z w : CPlane) (hf : ContDiff ℝ ∞ f) :
    bar u (fun y => f (y + w)) z = bar u f (z + w) := by
  let g : CPlane → CPlane := fun y => y + w
  have hg : ContDiffAt ℂ ∞ g z := contDiffAt_id.add contDiffAt_const
  have h : fderiv ℂ g z = ContinuousLinearMap.id ℂ CPlane := by
    unfold g
    rw [fderiv_add_const, fderiv_fun_id]
  exact (bar_comp u hg (hf.contDiffAt (x := g z))).trans
    (by rw [h] <;> rfl)

theorem disk_comm (u v z : CPlane) (hf : ContDiff ℝ ∞ f) :
    bar u (disk v f) z = disk v (bar u f) z := by
  unfold disk
  rw [bar_avg 1 (avg_smooth period (kernel_smooth v hf))]
  apply intervalIntegral.integral_congr
  intro r _
  let G : CPlane × ℝ → E := fun p => kernelIntegrand v f ((p.1,r),p.2)
  have hg : ContDiff ℝ ∞ G := (kernel_smooth v hf).comp
    ((contDiff_fst.prodMk (contDiff_const (c := r))).prodMk contDiff_snd)
  change bar u (avg period G) z = _
  rw [bar_avg period hg]
  apply intervalIntegral.integral_congr
  intro t _
  let w := r • ray v t
  have h : ContDiffAt ℝ ∞ (fun y => f (y+w)) z :=
    hf.contDiffAt.comp z (contDiffAt_id.add contDiffAt_const)
  change bar u (conj (phase t) • (fun y => f (y+w))) z =
    conj (phase t) • bar u f (z+w)
  rw [bar_scale u _ h, bar_translate u z w hf]

theorem solve_comm (u v z : CPlane) (hf : ContDiff ℝ ∞ f) :
    bar u (diskPrimitive v f) z = diskPrimitive v (bar u f) z := by
  unfold diskPrimitive
  rw [bar_scale u _ (disk_smooth v hf).contDiffAt, disk_comm u v z hf] <;> rfl

theorem solve_eq (v z : CPlane) (hf : ContDiff ℝ ∞ f)
    (h : ∀ t, f (orbit v z 1 t) = 0) : bar v (diskPrimitive v f) z = f z := by
  have h₀ : mean v z f 1 = 0 := by simp [mean, h]
  have hp : (period : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  have e : disk v (bar v f) z = mean v z f 1 - period • f z := polar_integral v z hf
  rw [solve_comm v v z hf]
  change (-(period : ℂ)⁻¹) • disk v (bar v f) z = _
  rw [e, h₀, zero_sub, neg_smul, smul_neg, neg_neg, ← IsScalarTower.algebraMap_smul ℂ period (f z)]
  exact inv_smul_smul₀ hp (f z)

theorem solve_transverse (u v z : CPlane) (hf : ContDiff ℝ ∞ f)
    (h : ∀ r t, bar u f (orbit v z r t) = 0) : bar u (diskPrimitive v f) z = 0 := by
  rw [solve_comm u v z hf]
  simp [diskPrimitive, disk, avg, kernelIntegrand, h]

end QHD.StacksBridge.HodgeComparison.Dolbeault
