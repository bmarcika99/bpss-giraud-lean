import QHD.StacksBridge.DolbeaultPlane
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Tactic.Linarith

/-! # Compactness of uniformly bounded holomorphic functions in a surface chart

Take the topology of uniform convergence on compact subsets of the open
set. The estimate on complex lines applies also to differences with
values in the space of linear maps. Induction therefore proves complex
smoothness of every limit without a separate Hartogs theorem.
-/

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff Uniformity

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000

section Estimates

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {s : Set CPlane} {x : CPlane} {r M : ℝ}

/-- The operator norm version of the Cauchy estimate, by restricting
to complex lines of radius r / ‖v‖. -/
theorem chart_cauchy_bound (f : CPlane → F) (hr : 0 < r)
    (hd : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (hm : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg ((norm_nonneg _).trans (hm x hx)) hr.le)
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let R := r / ‖v‖
  have hR : 0 < R := div_pos hr hp
  let g : ℂ → CPlane := fun t => x + t • v
  have hg (z : ℂ) : HasDerivAt g v z := by
    simpa only [one_smul] using ((hasDerivAt_id' z).smul_const v).const_add x
  have hmem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) : g z ∈ closedBall x r := by
    rw [mem_closedBall,dist_zero_right] at hz
    rw [mem_closedBall,dist_eq_norm]
    change ‖x + z • v - x‖ ≤ r
    rw [add_sub_cancel_left,norm_smul]
    exact (le_div_iff₀ hp).mp hz
  have hdg : DiffContOnCl ℂ (f ∘ g) (ball (0 : ℂ) R) := by
    have H (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R) :
        DifferentiableAt ℂ (f ∘ g) z :=
      (hd _ (hmem hz)).comp z (hg z).differentiableAt
    exact ⟨fun z hz => (H z (ball_subset_closedBall hz)).differentiableWithinAt,
      fun z hz => (H z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdg
    (fun z hz => hm _ (hmem (sphere_subset_closedBall hz)))
  have e : deriv (f ∘ g) 0 = fderiv ℂ f x v := by
    have h₀ : g 0 = x := by simp [g]
    have h' := ((hd _ (hmem (z := 0) (mem_closedBall_self hR.le))).hasFDerivAt.comp_hasDerivAt
      (0 : ℂ) (hg 0)).deriv
    rwa [h₀] at h'
  rw [e] at h
  exact h.trans_eq (by unfold R; rw [div_div_eq_mul_div,div_mul_eq_mul_div])

theorem chart_inner_ball (hs : IsOpen s) (hx : x ∈ s) :
    ∃ r : ℝ, 0 < r ∧ closedBall x (r+r) ⊆ s := by
  obtain ⟨R,hR,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  exact ⟨R/2,half_pos hR,by rw [add_halves]; exact h⟩

theorem chart_ball_subset {y : CPlane} (hy : y ∈ ball x r) :
    closedBall y r ⊆ closedBall x (r+r) :=
  fun z hz => (dist_triangle z y x).trans
    (add_le_add (mem_closedBall.mp hz) (mem_ball.mp hy).le)

variable {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → CPlane → F} {g : CPlane → F}

theorem chart_derivatives_cauchy (hr : 0 < r)
    (hf : ∀ i y, y ∈ closedBall x (r+r) → DifferentiableAt ℂ (f i) y)
    (hl : TendstoUniformlyOn f g l (closedBall x (r+r))) :
    UniformCauchySeqOn (fun i => fderiv ℂ (f i)) l (ball x r) := by
  intro u hu
  obtain ⟨ε,hε,he⟩ := Metric.mem_uniformity_dist.mp hu
  have hδ : 0 < ε / 2 * r := mul_pos (half_pos hε) hr
  filter_upwards [hl.uniformCauchySeqOn _ (Metric.dist_mem_uniformity hδ)] with m hm
  intro y hy
  apply he
  rw [dist_eq_norm]
  have sub := chart_ball_subset hy
  have eq := ((hf m.1 y (sub (mem_closedBall_self hr.le))).hasFDerivAt.sub
    (hf m.2 y (sub (mem_closedBall_self hr.le))).hasFDerivAt).fderiv
  rw [← eq]
  have h : ‖fderiv ℂ (f m.1 - f m.2) y‖ ≤ (ε / 2 * r) / r := by
    apply chart_cauchy_bound _ hr
    · exact fun z hz => (hf _ z (sub hz)).sub (hf _ z (sub hz))
    · intro z hz
      have hh : dist (f m.1 z) (f m.2 z) < ε / 2 * r := hm z (sub hz)
      rw [dist_eq_norm] at hh
      exact hh.le
  rw [mul_div_cancel_right₀ _ hr.ne'] at h
  exact h.trans_lt (half_lt_self hε)

variable [CompleteSpace F]

theorem chart_derivatives_limit (hr : 0 < r)
    (hf : ∀ i y, y ∈ closedBall x (r+r) → DifferentiableAt ℂ (f i) y)
    (hl : TendstoUniformlyOn f g l (closedBall x (r+r))) :
    DifferentiableOn ℂ g (ball x r) ∧
      TendstoUniformlyOn (fun i => fderiv ℂ (f i)) (fderiv ℂ g) l (ball x r) := by
  have h := chart_derivatives_cauchy hr hf hl
  have lim (y : CPlane) (hy : y ∈ ball x r) :
      ∃ z, Tendsto (fun i => fderiv ℂ (f i) y) l (𝓝 z) :=
    CompleteSpace.complete (h.cauchy_map hy)
  choose! d hd using lim
  have hd' := h.tendstoUniformlyOn_of_tendsto hd
  have sub (y : CPlane) (hy : y ∈ ball x r) : y ∈ closedBall x (r+r) :=
    chart_ball_subset hy (mem_closedBall_self hr.le)
  have he (y : CPlane) (hy : y ∈ ball x r) : HasFDerivAt g (d y) y :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hd'
      (fun i z hz => (hf i z (sub z hz)).hasFDerivAt)
      (fun z hz => hl.tendsto_at (sub z hz)) hy
  exact ⟨fun y hy => (he y hy).differentiableAt.differentiableWithinAt,
    hd'.congr_right (fun y hy => (he y hy).fderiv.symm)⟩

theorem chart_limit_finite_order (n : ℕ) (hs : IsOpen s)
    (hf : ∀ i, ContDiffOn ℂ ∞ (f i) s) (hl : TendstoUniformlyOn f g l s) :
    ContDiffOn ℂ n g s := by
  induction n generalizing F s with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hl.continuousOn (Eventually.of_forall fun i => (hf i).continuousOn).frequently
  | succ n ih =>
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨r,hr,hsub⟩ := chart_inner_ball hs hx
    have sub : ball x r ⊆ s :=
      fun _ hy => hsub (chart_ball_subset hy (mem_closedBall_self hr.le))
    obtain ⟨hd,hlim⟩ := chart_derivatives_limit hr (fun i y hy =>
      ((hf i).contDiffAt (hs.mem_nhds (hsub hy))).differentiableAt (by simp)) (hl.mono hsub)
    refine ⟨ball x r,isOpen_ball,mem_ball_self hr,?_⟩
    rw [Set.inter_eq_self_of_subset_right sub,Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen
      isOpen_ball]
    refine ⟨hd,by simp,?_⟩
    exact ih (F := CPlane →L[ℂ] F) (f := fun i => fderiv ℂ (f i)) isOpen_ball
      (fun i => ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp (hf i)).2.mono sub) hlim

end Estimates

section Montel

variable {s : Set CPlane} {M : ℝ}

def chartCompacta (s : Set CPlane) : Set (Set CPlane) := {K | IsCompact K ∧ K ⊆ s}

abbrev ChartMaps (s : Set CPlane) := UniformOnFun CPlane ℂ (chartCompacta s)

abbrev readChart {s : Set CPlane} : ChartMaps s → CPlane → ℂ :=
  UniformOnFun.toFun (chartCompacta s)

def chartFamily (s : Set CPlane) (M : ℝ) : Set (ChartMaps s) :=
  {u | ContDiffOn ℂ ∞ (readChart u) s ∧ ∀ x ∈ s, ‖readChart u x‖ ≤ M}

theorem chartFamily_equicontinuous (hs : IsOpen s) {x : CPlane} (hx : x ∈ s) :
    EquicontinuousAt (fun u : chartFamily s M => readChart u.val) x := by
  obtain ⟨r,hr,hsub⟩ := chart_inner_ball hs hx
  have sub (y : CPlane) (hy : y ∈ ball x r) : y ∈ s :=
    hsub (chart_ball_subset hy (mem_closedBall_self hr.le))
  have hdist : Tendsto (fun y : CPlane => dist y x) (𝓝 x) (𝓝 (0 : ℝ)) := by
    simpa using
      (continuous_id.dist (continuous_const : Continuous fun _ : CPlane => x)).tendsto x
  have lim : Tendsto (fun y => (M/r) * dist y x) (𝓝 x) (𝓝 0) := by
    simpa only [dist_self, mul_zero] using
      Filter.Tendsto.const_mul (M/r) hdist
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  filter_upwards [ball_mem_nhds x hr,lim.eventually (gt_mem_nhds hε)] with y hy he
  intro u
  let f := readChart u.val
  have hd (z : CPlane) (hz : z ∈ s) : DifferentiableAt ℂ f z :=
    (u.property.1.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have hb (z : CPlane) (hz : z ∈ ball x r) : ‖fderiv ℂ f z‖ ≤ M/r :=
    chart_cauchy_bound _ hr (fun w hw => hd w (hsub (chart_ball_subset hz hw)))
      (fun w hw => u.property.2 w (hsub (chart_ball_subset hz hw)))
  have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hd z (sub z hz)) hb (mem_ball_self hr) hy
  change dist (f x) (f y) < ε
  rw [dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at he
  exact h.trans_lt he

theorem chartFamily_closed (hs : IsOpen s) : IsClosed (chartFamily s M) := by
  rw [← closure_subset_iff_isClosed]
  intro u hu
  let S := chartFamily s M
  let l := Filter.comap ((↑) : S → ChartMaps s) (𝓝 u)
  haveI : l.NeBot := mem_closure_iff_comap_neBot.mp hu
  have ht : Tendsto ((↑) : S → ChartMaps s) l (𝓝 u) := tendsto_comap
  have h := UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp ht
  constructor
  · apply contDiffOn_infty.mpr
    intro n
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
    have sub : s ∩ ball x r ⊆ closedBall x r := fun _ hy => ball_subset_closedBall hy.2
    exact ⟨ball x r,isOpen_ball,mem_ball_self hr,
      chart_limit_finite_order n (hs.inter isOpen_ball)
        (fun v : S => v.property.1.mono Set.inter_subset_left)
        ((h (closedBall x r) ⟨isCompact_closedBall _ _,hsub⟩).mono sub)⟩
  · intro x hx
    have hc := (h {x} ⟨isCompact_singleton,Set.singleton_subset_iff.mpr hx⟩).tendsto_at
      (Set.mem_singleton x)
    exact le_of_tendsto hc.norm (Eventually.of_forall fun v => v.property.2 x hx)

/-- Montel compactness for scalar holomorphic functions of two variables,
with the topology of uniform convergence on compact subsets. -/
theorem chartFamily_compact (hs : IsOpen s) : IsCompact (chartFamily s M) := by
  have emb : Topology.IsClosedEmbedding
      (UniformOnFun.ofFun (chartCompacta s) ∘ (readChart (s := s))) :=
    Topology.IsClosedEmbedding.id
  have h := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := readChart (s := s)) (s := chartFamily s M)
    (fun K (hK : K ∈ chartCompacta s) => hK.1) emb
    (fun K hK x hx => (chartFamily_equicontinuous hs (hK.2 hx)).equicontinuousWithinAt K)
    (fun K hK x hx => ⟨closedBall 0 M,isCompact_closedBall _ _,fun f hf =>
      mem_closedBall.mpr (by rw [dist_zero_right]; exact hf.2 x (hK.2 hx))⟩)
  rwa [(chartFamily_closed hs).closure_eq] at h

end Montel

end QHD.StacksBridge.Analytification
