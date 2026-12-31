import QHD.StacksBridge.DolbeaultHomotopy
import QHD.StacksBridge.DolbeaultKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Local exactness of the Dolbeault complex in dimension two -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

variable {f : CPlane → E} {z : CPlane}

/-- The outer radius is strictly smaller than both the given radius and
one half. Thus the unit circle at any nearby centre misses the support. -/
theorem small_cutoff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [HasContDiffBump P] (x : P) {r : ℝ} (hr : 0 < r) :
    ∃ b : ContDiffBump x, b.rOut < r ∧ b.rOut < 1 / 2 := by
  let d : ℝ := min r (1 / 2)
  have hd : 0 < d := lt_min hr (by norm_num)
  exact ⟨⟨d/2/2, d/2, half_pos (half_pos hd), half_lt_self (half_pos hd)⟩,
    (half_lt_self hd).trans_le (min_le_left _ _),
    (half_lt_self hd).trans_le (min_le_right _ _)⟩

theorem circle_misses {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [HasContDiffBump P] {x : P} (b : ContDiffBump x) (hb : b.rOut < 1 / 2)
    {p w : P} (hp : dist p x < 1 / 2) (hw : dist w p = 1) : b w = 0 := by
  apply b.zero_of_le_dist
  have ht := dist_triangle w x p
  rw [dist_comm x p, hw] at ht
  linarith

theorem extend_near (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) :
    ∃ g : CPlane → E, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 z] f ∧
      ∀ᶠ p in 𝓝 z, ∀ t, g (orbit axisX p 1 t) = 0 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (show {y | ContDiffAt ℝ ∞ f y} ∈ 𝓝 z from hf)
  obtain ⟨b, hb, hb'⟩ := small_cutoff z hr
  refine ⟨fun y => b y • f y, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro y
    by_cases hy : dist y z < r
    · have hfy : ContDiffAt ℝ ∞ f y := h (Metric.mem_ball.mpr hy)
      exact b.contDiffAt.smul hfy
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      have ho : IsOpen {w : CPlane | b.rOut < dist w z} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have hm : y ∈ {w : CPlane | b.rOut < dist w z} := hb.trans_le (le_of_not_gt hy)
      filter_upwards [ho.mem_nhds hm] with w hw
      exact (congrArg (fun t : ℝ => t • f w) (b.zero_of_le_dist
        (le_of_lt (show b.rOut < dist w z from hw)))).trans (zero_smul _ _)
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [show b y = 1 from hy, one_smul]
  · filter_upwards [Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 2 by norm_num)] with p hp
    intro t
    have e : dist (orbit axisX p 1 t) p = 1 := by
      simp [orbit, ray, axisX, Prod.dist_eq, dist_eq_norm, Prod.norm_def, phase_norm]
    rw [circle_misses b hb' (Metric.mem_ball.mp hp) e, zero_smul]

variable [CompleteSpace E]

theorem primitive_X (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) :
    ∃ g : CPlane → E, ContDiff ℝ ∞ g ∧ bar axisX g =ᶠ[𝓝 z] f := by
  obtain ⟨a, ha, e, bd⟩ := extend_near hf
  refine ⟨diskPrimitive axisX a, solve_smooth _ ha, ?_⟩
  filter_upwards [e, bd] with p hp hp'
  exact (solve_eq axisX p ha hp').trans hp

theorem bar_snd {a : ℂ → ℂ} (ha : ContDiff ℝ ∞ a) (p : CPlane) :
    bar axisX (a ∘ Prod.snd) p = 0 := by
  have dg : DifferentiableAt ℝ (@Prod.snd ℂ ℂ) p :=
    differentiableAt_snd
  have e (u : CPlane) : fderiv ℝ (a ∘ Prod.snd) p u = fderiv ℝ a p.2 u.2 := by
    rw [fderiv_comp p (ha.differentiable (by simp) _) dg, fderiv_snd] <;> rfl
  change fderiv ℝ (a ∘ Prod.snd) p axisX + I • fderiv ℝ (a ∘ Prod.snd) p (I • axisX) = 0
  rw [e, e, Prod.smul_snd]
  simp [axisX]

/-- Only cut off in the second coordinate after solving the first
equation. The first derivative of the new cutoff vanishes identically. -/
theorem primitive_Y (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y)
    (hx : ∀ᶠ y in 𝓝 z, bar axisX f y = 0) :
    ∃ g : CPlane → E, ContDiff ℝ ∞ g ∧ bar axisY g =ᶠ[𝓝 z] f ∧
      ∀ᶠ y in 𝓝 z, bar axisX g y = 0 := by
  obtain ⟨a, ha, ea, _⟩ := extend_near hf
  have hax : ∀ᶠ y in 𝓝 z, bar axisX a y = 0 := by
    filter_upwards [ea.eventuallyEq_nhds, hx] with y ey hy
    exact (bar_germ axisX ey).trans hy
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (show {y | bar axisX a y = 0} ∈ 𝓝 z from hax)
  obtain ⟨b, hb, hb'⟩ := small_cutoff z.2 hr
  let c : ℂ → ℂ := fun y => (b y : ℂ)
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  let k : CPlane → E := fun y => c y.2 • a y
  have hk : ContDiff ℝ ∞ k := (hc.comp contDiff_snd).smul ha
  have hka : k =ᶠ[𝓝 z] f := by
    filter_upwards [ea, (continuous_snd.continuousAt (x := z)).eventually b.eventuallyEq_one] with y hy eb
    simp only [k, c, show b y.2 = 1 from eb, Complex.ofReal_one, one_smul, hy]
  refine ⟨diskPrimitive axisY k, solve_smooth _ hk, ?_, ?_⟩
  · filter_upwards [hka, Metric.ball_mem_nhds z (show (0 : ℝ) < 1 / 2 by norm_num)] with p ep hp
    apply Eq.trans _ ep
    apply solve_eq axisY p hk
    intro t
    have e : dist (orbit axisY p 1 t).2 p.2 = 1 := by
      simp [orbit, ray, axisY, dist_eq_norm, phase_norm]
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    simp only [k, c, circle_misses b hb' hp.2 e, Complex.ofReal_zero, zero_smul]
  · filter_upwards [Metric.ball_mem_nhds z hr] with p hp
    apply solve_transverse _ _ _ hk
    intro s t
    let w := orbit axisY p s t
    change bar axisX (fun y => (c ∘ Prod.snd) y • a y) w = 0
    rw [bar_product axisX (hc.comp contDiff_snd).contDiffAt ha.contDiffAt,
      bar_snd hc, zero_smul, add_zero]
    by_cases hw : dist w.2 z.2 < r
    · have he : w.1 = p.1 := by simp [w, orbit, ray, axisY]
      have hmem : w ∈ Metric.ball z r := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, he]
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
        exact ⟨hp.1,hw⟩
      rw [show bar axisX a w = 0 from h hmem, smul_zero]
    · have e := b.zero_of_le_dist (hb.le.trans (le_of_not_gt hw))
      simp [c, e]

theorem primitive_one {a : CPlane → E × E}
    (ha : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ a y) (hc : ∀ᶠ y in 𝓝 z, curl a y = 0) :
    ∃ g : CPlane → E, ContDiff ℝ ∞ g ∧ grad g =ᶠ[𝓝 z] a := by
  obtain ⟨g, hg, eg⟩ := primitive_X
    (f := fun y => (a y).1) (ha.mono fun _ hy => hy.fst)
  let b := (fun y => (a y).2) - bar axisY g
  have hb : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ b y :=
    ha.mono fun _ hy => hy.snd.sub (bar_smooth axisY hg.contDiffAt)
  have hx : ∀ᶠ y in 𝓝 z, bar axisX b y = 0 := by
    filter_upwards [ha, hc, eg.eventuallyEq_nhds] with y hy cy ey
    unfold b
    rw [bar_sub axisX hy.snd (bar_smooth axisY hg.contDiffAt),
      bar_comm axisX axisY hg.contDiffAt, bar_germ axisY ey]
    exact cy
  obtain ⟨k, hk, ek, e₀⟩ := primitive_Y hb hx
  refine ⟨g+k, hg.add hk, ?_⟩
  filter_upwards [eg, ek, e₀] with y e₁ e₂ e₃
  change (bar axisX (g+k) y, bar axisY (g+k) y) = a y
  rw [bar_add axisX hg.contDiffAt hk.contDiffAt, bar_add axisY hg.contDiffAt hk.contDiffAt,
    e₁, e₂, e₃, add_zero]
  change ((a y).1, bar axisY g y + ((a y).2 - bar axisY g y)) = a y
  rw [add_comm (bar axisY g y), sub_add_cancel]

theorem primitive_two (hf : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f y) :
    ∃ a : CPlane → E × E, ContDiff ℝ ∞ a ∧ curl a =ᶠ[𝓝 z] f := by
  obtain ⟨g,hg,e⟩ := primitive_X hf
  refine ⟨fun y => (0,g y), contDiff_const.prodMk hg, ?_⟩
  filter_upwards [e] with y hy
  change bar axisX g y - bar axisY (fun _ => (0 : E)) y = _
  rw [bar_holomorphic axisY contDiffAt_const, sub_zero, hy]

end QHD.StacksBridge.HodgeComparison.Dolbeault
