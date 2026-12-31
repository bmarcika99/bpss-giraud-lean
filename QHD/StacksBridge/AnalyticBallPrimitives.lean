import QHD.StacksBridge.AnalyticLinearPrimitives

/-! # Uniform local solutions on a pair of concentric polydiscs

All radii, cutoffs, and bounds are chosen once for the full input
family. In the product norm the open ball is a polydisc.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

open Set Filter Complex Metric
open scoped Topology ContDiff ComplexConjugate

variable {X : Type} [AddCommGroup X] [Module ℂ X]
    {z : CPlane} {r M : ℝ} {P : X → Prop}

def secondBump (b : ContDiffBump z.2) (w : CPlane) : ℂ := b w.2

theorem second_smooth (b : ContDiffBump z.2) : ContDiff ℝ ∞ (secondBump (z := z) b) :=
  Complex.ofRealCLM.contDiff.comp (b.contDiff.comp contDiff_snd)

theorem second_flat (b : ContDiffBump z.2) (w : CPlane) :
    bar axisX (secondBump (z := z) b) w = 0 :=
  bar_snd (Complex.ofRealCLM.contDiff.comp b.contDiff) w

theorem second_out (b : ContDiffBump z.2) (w : CPlane) (h : b.rOut < dist w.2 z.2) :
    secondBump (z := z) b w = 0 ∧ bar axisY (secondBump (z := z) b) w = 0 := by
  have e : secondBump (z := z) b =ᶠ[𝓝 w] fun _ => 0 := by
    have ho : IsOpen {v : CPlane | b.rOut < dist v.2 z.2} :=
      isOpen_lt continuous_const (continuous_snd.dist continuous_const)
    filter_upwards [ho.mem_nhds h] with u hu
    exact (congrArg Complex.ofReal (b.zero_of_le_dist
      (le_of_lt (show b.rOut < dist u.2 z.2 from hu)))).trans ofReal_zero
  exact ⟨e.self_of_nhds,(bar_germ axisY e).trans (bar_holomorphic _ contDiffAt_const)⟩

theorem second_in (b : ContDiffBump z.2) (w : CPlane) (h : dist w.2 z.2 < b.rIn) :
    secondBump (z := z) b w = 1 ∧ bar axisY (secondBump (z := z) b) w = 0 := by
  have e : secondBump (z := z) b =ᶠ[𝓝 w] fun _ => 1 := by
    filter_upwards [(continuous_snd.tendsto w).eventually
      (b.eventuallyEq_one_of_mem_ball (mem_ball.mpr h))] with u hu
    exact (congrArg Complex.ofReal (show b u.2 = 1 from hu)).trans ofReal_one
  exact ⟨e.self_of_nhds,(bar_germ axisY e).trans (bar_holomorphic _ contDiffAt_const)⟩

theorem second_bar_bound (b : ContDiffBump z.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖bar axisY (secondBump (z := z) b) w‖ ≤ C := by
  let c : ℂ → ℂ := fun u => (b u : ℂ)
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  let f := bar axisY (secondBump (z := z) b)
  have eq (w : CPlane) : f w = f (z.1,w.2) := by
    have a (v p : CPlane) :
        fderiv ℝ (secondBump (z := z) b) p v = fderiv ℝ c p.2 v.2 := by
      change fderiv ℝ (c ∘ Prod.snd) p v = _
      have dg : DifferentiableAt ℝ (@Prod.snd ℂ ℂ) p := differentiableAt_snd
      rw [fderiv_comp p (hc.differentiable (by simp) _) dg,fderiv_snd] <;> rfl
    simp only [f,bar,rd,Pi.smul_apply,Pi.add_apply,a]
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun _ =>
    (bar_smooth axisY (second_smooth (z := z) b).contDiffAt).continuousAt
  have h : Continuous (fun t : ℂ => f (z.1,t)) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨A,hA⟩ := (isCompact_closedBall z.2 b.rOut).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max 0 A,le_max_left _ _,fun w => ?_⟩
  by_cases hw : dist w.2 z.2 ≤ b.rOut
  · change ‖f w‖ ≤ _
    rw [eq w]
    exact (hA _ (mem_closedBall.mpr hw)).trans (le_max_right _ _)
  · rw [(second_out (z := z) b w (lt_of_not_ge hw)).2,norm_zero]
    exact le_max_left _ _

def leftCoeff (a : X →ₗ[ℂ] (CPlane → CPlane)) : X →ₗ[ℂ] (CPlane → ℂ) :=
  LinearMap.pi fun w => (LinearMap.fst ℂ ℂ ℂ).comp ((LinearMap.proj w).comp a)

def rightCoeff (a : X →ₗ[ℂ] (CPlane → CPlane)) : X →ₗ[ℂ] (CPlane → ℂ) :=
  LinearMap.pi fun w => (LinearMap.snd ℂ ℂ ℂ).comp ((LinearMap.proj w).comp a)

theorem solve_ball_one (a : X →ₗ[ℂ] (CPlane → CPlane)) (hr : 0 < r)
    (hs : ∀ x, ∀ w ∈ ball z r, ContDiffAt ℝ ∞ (a x) w)
    (hc : ∀ x, ∀ w ∈ ball z r, curl (a x) w = 0)
    (hm : 0 ≤ M) (h : ∀ x, P x → ∀ w ∈ ball z r, ‖a x w‖ ≤ M) :
    ∃ (s N : ℝ) (g : X →ₗ[ℂ] (CPlane → ℂ)), 0 < s ∧ s < r ∧
      (∀ x, ContDiff ℝ ∞ (g x)) ∧ (∀ x, ∀ w ∈ ball z s, grad (g x) w = a x w) ∧
      ∀ x, P x → ∀ w, ‖g x w‖ ≤ N := by
  obtain ⟨b,hb,hb'⟩ := small_cutoff z hr
  obtain ⟨c,ht,ht'⟩ := small_cutoff z.2 b.rIn_pos
  let χ := secondBump (z := z) c
  have hχ : ContDiff ℝ ∞ χ := second_smooth (z := z) c
  have hf := trim_smooth (f := leftCoeff a) hb (fun x w hw => (hs x w hw).fst)
  have hg := trim_smooth (f := rightCoeff a) hb (fun x w hw => (hs x w hw).snd)
  obtain ⟨C,hC,hbar⟩ := second_bar_bound (z := z) c
  let f := trim b (leftCoeff a)
  let g := trim b (rightCoeff a)
  have hl := c.rIn_lt_rOut.trans ht
  have hhalf := c.rIn_lt_rOut.trans ht'
  refine ⟨c.rIn,M+C*M,pairFamily χ f g hχ hf hg,c.rIn_pos,
    hl.trans (b.rIn_lt_rOut.trans hb),fun x => pairPrimitive_smooth hχ (hf x) (hg x),?_,?_⟩
  · intro x w hw
    have hin : w ∈ ball z b.rIn := mem_ball.mpr ((mem_ball.mp hw).trans hl)
    have hw' := mem_ball.mp hw
    rw [Prod.dist_eq,max_lt_iff] at hw'
    obtain ⟨h₁,h₀⟩ := second_in (z := z) c w hw'.2
    have ht₁ : ∀ t, χ (orbit axisY w 1 t) = 0 ∧ bar axisY χ (orbit axisY w 1 t) = 0 := by
      intro t
      have e : dist (orbit axisY w 1 t).2 w.2 = 1 := by
        simp [orbit,ray,axisY,dist_eq_norm,phase_norm]
      apply second_out (z := z) c
      have htri := dist_triangle (orbit axisY w 1 t).2 z.2 w.2
      rw [e,dist_comm z.2 w.2] at htri
      linarith [hw'.2]
    have hx (u t : ℝ) : (orbit axisY w u t).1 = w.1 := by simp [orbit,ray,axisY]
    have e : grad (pairPrimitive χ (f x) (g x)) w = (f x w,g x w) := by
      apply pairPrimitive_grad w hχ (hf x) (hg x) (second_flat (z := z) c) h₁ h₀ ht₁
      · intro u t hne
        let v := orbit axisY w u t
        have hdist : dist v.2 z.2 ≤ c.rOut := le_of_not_gt fun hv =>
          hne (second_out (z := z) c v hv).1
        have hv : v ∈ ball z b.rIn := by
          rw [mem_ball,Prod.dist_eq,max_lt_iff]
          exact ⟨by rw [show v.1 = w.1 from hx u t]; exact hw'.1.trans hl,hdist.trans_lt ht⟩
        have e₁ : g x =ᶠ[𝓝 v] rightCoeff a x := trim_germ hv _ _
        have e₂ : f x =ᶠ[𝓝 v] leftCoeff a x := trim_germ hv _ _
        exact (bar_germ axisX e₁).trans ((sub_eq_zero.mp
          (hc x v (mem_ball.mpr ((mem_ball.mp hv).trans (b.rIn_lt_rOut.trans hb))))).trans
          (bar_germ axisY e₂).symm)
      · intro u t _ v
        exact trim_boundary hb' (leftCoeff a) x (w := orbit axisY w u t)
          (by rw [hx]; exact hw'.1.trans hhalf) v
    exact e.trans (Prod.ext (trim_germ hin (leftCoeff a) x).self_of_nhds
      (trim_germ hin (rightCoeff a) x).self_of_nhds)
  · intro x hx w
    have hχ₁ (p : CPlane) : ‖χ p‖ ≤ 1 := by
      change ‖(c p.2 : ℂ)‖ ≤ 1
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg c.nonneg]
      exact c.le_one
    have hf' : ∀ y, ‖f x y‖ ≤ M :=
      trim_bound (f := leftCoeff a) hb hm (fun v hv y hy =>
        (norm_fst_le (a v y)).trans (h v hv y hy)) hx
    have hg' : ∀ y, ‖g x y‖ ≤ M :=
      trim_bound (f := rightCoeff a) hb hm (fun v hv y hy =>
        (norm_snd_le (a v y)).trans (h v hv y hy)) hx
    exact pairPrimitive_bound w hC hχ₁ hbar hf' hg'

theorem solve_ball_two (a : X →ₗ[ℂ] (CPlane → ℂ)) (hr : 0 < r)
    (hs : ∀ x, ∀ w ∈ ball z r, ContDiffAt ℝ ∞ (a x) w)
    (hm : 0 ≤ M) (h : ∀ x, P x → ∀ w ∈ ball z r, ‖a x w‖ ≤ M) :
    ∃ (s N : ℝ) (g : X →ₗ[ℂ] (CPlane → CPlane)), 0 < s ∧ s < r ∧
      (∀ x, ContDiff ℝ ∞ (g x)) ∧ (∀ x, ∀ w ∈ ball z s, curl (g x) w = a x w) ∧
      ∀ x, P x → ∀ w, ‖g x w‖ ≤ N := by
  obtain ⟨b,hb,hb'⟩ := small_cutoff z hr
  let f := trim b a
  have hf := trim_smooth hb hs
  let g := diskFamily axisX f hf
  let G : X →ₗ[ℂ] (CPlane → CPlane) := LinearMap.pi fun w =>
    (0 : X →ₗ[ℂ] ℂ).prod ((LinearMap.proj w).comp g)
  refine ⟨b.rIn,M,G,b.rIn_pos,b.rIn_lt_rOut.trans hb,
    fun x => contDiff_const.prodMk (solve_smooth axisX (hf x)),?_,?_⟩
  · intro x w hw
    change bar axisX (diskPrimitive axisX (f x)) w - bar axisY (fun _ => (0 : ℂ)) w = a x w
    rw [bar_holomorphic axisY contDiffAt_const,sub_zero,solve_eq axisX w (hf x)]
    · exact (trim_germ hw a x).self_of_nhds
    · have hw' := mem_ball.mp hw
      rw [Prod.dist_eq,max_lt_iff] at hw'
      exact trim_boundary hb' a x (hw'.1.trans (b.rIn_lt_rOut.trans hb'))
  · intro x hx w
    change ‖((0 : ℂ),diskPrimitive axisX (f x) w)‖ ≤ M
    rw [Prod.norm_def,norm_zero,max_le_iff]
    exact ⟨hm,diskPrimitive_bound _ _ (trim_bound hb hm h hx)⟩

end QHD.StacksBridge.HodgeComparison.Dolbeault
