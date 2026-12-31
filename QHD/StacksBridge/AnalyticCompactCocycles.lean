import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sequences
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finiteness from a compact improvement of cocycles

Use a norm on representatives. Neither completeness of the space of
smooth cocycles nor a Hausdorff quotient by boundaries is needed.
If K is compact and leaves the class of every cocycle unchanged,
the class map factors through the finite dimensional cokernel of 1 − K.
We prove the closed range assertion before using the quotient norm.
-/

noncomputable section

open Set Filter Topology

namespace QHD.StacksBridge.Analytification

set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (K : E →L[ℂ] E) (hk : IsCompactOperator K)

abbrev residual : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - K

theorem residual_add (x : E) : residual K x + K x = x := sub_add_cancel _ _

include hk in
/-- On the unit ball, a sufficiently small residual puts the vector
within distance one half of a fixed vector. -/
theorem near_fixed_vector :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ ≤ 1 → ‖residual K x‖ < δ →
      ∃ z : E, residual K z = 0 ∧ ‖x - z‖ < 1 / 2 := by
  by_contra! h
  obtain ⟨ε,_,hpos,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x unit small far using fun n => h (ε n) (hpos n)
  have lim : Tendsto (fun n => residual K (x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (small n).le) hlim
  have hk' : IsCompactOperator K.toLinearMap := hk
  obtain ⟨D,hD,sub⟩ := hk'.image_closedBall_subset_compact 1
  obtain ⟨z,_,φ,hφ,hz⟩ := hD.tendsto_subseq (x := fun n => K (x n))
    (fun n => sub ⟨x n,by simpa only [Metric.mem_closedBall, dist_zero_right] using unit n,rfl⟩)
  have hs : Tendsto (fun n => residual K (x (φ n))) atTop (𝓝 0) :=
    lim.comp hφ.tendsto_atTop
  have hx : Tendsto (fun n => x (φ n)) atTop (𝓝 z) := by
    simpa only [Function.comp_def, Pi.add_apply, residual_add, zero_add] using hs.add hz
  have hfix : residual K z = 0 :=
    tendsto_nhds_unique ((residual K).continuous.continuousAt.tendsto.comp hx) hs
  have close := Metric.tendsto_nhds.mp hx (1 / 2) (by norm_num)
  obtain ⟨n,hn⟩ := close.exists
  rw [dist_eq_norm] at hn
  exact (far (φ n) z hfix).not_gt hn

include hk in
theorem residual_bounded_lifts (R : ℝ) :
    ∃ C : ℝ, ∀ b : E, b ∈ LinearMap.range (residual K).toLinearMap → ‖b‖ ≤ R →
      ∃ y : E, residual K y = b ∧ ‖y‖ ≤ C := by
  obtain ⟨δ,hδ,near⟩ := near_fixed_vector K hk
  let N := LinearMap.ker (residual K).toLinearMap
  refine ⟨max 2 (R / δ), ?_⟩
  intro b hb hR
  obtain ⟨x,hx⟩ := hb
  change residual K x = b at hx
  obtain ⟨y,hy,hy'⟩ := Submodule.Quotient.norm_mk_lt (N.mkQ x) (show (0 : ℝ) < 1 by norm_num)
  change N.mkQ y = N.mkQ x at hy
  have e : y - x ∈ N := (Submodule.Quotient.eq N).mp hy
  change residual K (y - x) = 0 at e
  rw [map_sub, hx, sub_eq_zero] at e
  refine ⟨y,e,?_⟩
  by_contra! h
  have h₂ : 2 < ‖y‖ := (le_max_left _ _).trans_lt h
  have hp : 0 < ‖y‖ := by linarith
  have hlt : R < ‖y‖ * δ := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt h)
  let c : ℂ := (‖y‖ : ℂ)⁻¹
  have hc : ‖c‖ = ‖y‖⁻¹ := by simp [c]
  have hu : ‖c • y‖ ≤ 1 :=
    ((norm_smul c y).trans ((congrArg (fun r : ℝ => r * ‖y‖) hc).trans
      (inv_mul_cancel₀ hp.ne'))).le
  have hs : ‖residual K (c • y)‖ < δ := by
    rw [map_smul,e,norm_smul,hc,inv_mul_lt_iff₀ hp]
    exact hR.trans_lt hlt
  obtain ⟨z,hz,hclose⟩ := near (c • y) hu hs
  let d : ℂ := (‖y‖ : ℂ)
  have hd : ‖d‖ = ‖y‖ := by simp [d]
  have hd0 : d ≠ 0 := by
    intro hzero
    rw [hzero,norm_zero] at hd
    exact hp.ne' hd.symm
  have hdc : d * c = 1 := mul_inv_cancel₀ hd0
  have hN : d • z ∈ N := by
    change residual K (d • z) = 0
    rw [map_smul,hz,smul_zero]
  have ee : N.mkQ (y - d • z) = N.mkQ x := by
    rw [map_sub, show N.mkQ (d • z) = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hN,
      sub_zero,hy]
  have hq : ‖N.mkQ x‖ ≤ ‖y - d • z‖ := by
    rw [← ee]
    exact Submodule.Quotient.norm_mk_le N _
  have small : ‖y - d • z‖ < ‖y‖ * (1 / 2) := by
    have e' : d • (c • y - z) = y - d • z := by
      rw [smul_sub,smul_smul,hdc,one_smul]
    rw [← e', norm_smul, hd]
    exact mul_lt_mul_of_pos_left hclose hp
  linarith

include hk in
theorem residual_closed :
    IsClosed (LinearMap.range (residual K).toLinearMap : Set E) := by
  apply isSeqClosed_iff_isClosed.mp
  intro b x hb hx
  obtain ⟨C,hC⟩ := residual_bounded_lifts K hk (‖x‖ + 1)
  have lift (n : ℕ) :
      ∃ y : E, residual K y = b n ∧ (‖b n‖ ≤ ‖x‖ + 1 → ‖y‖ ≤ C) := by
    by_cases h : ‖b n‖ ≤ ‖x‖ + 1
    · obtain ⟨y,e,hy⟩ := hC _ (hb n) h
      exact ⟨y,e,fun _ => hy⟩
    · obtain ⟨y,e⟩ := hb n
      exact ⟨y,e,fun h' => (h h').elim⟩
  choose y hy bound using lift
  have hk' : IsCompactOperator K.toLinearMap := hk
  obtain ⟨D,hD,sub⟩ := hk'.image_closedBall_subset_compact C
  have he : ∀ᶠ n in atTop, K (y n) ∈ D := by
    filter_upwards [hx.norm.eventually (gt_mem_nhds (show ‖x‖ + 1 > ‖x‖ by linarith))] with n hn
    have hball : y n ∈ Metric.closedBall (0 : E) C := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        bound n (le_of_lt hn)
    exact sub ⟨y n, hball, rfl⟩
  obtain ⟨z,_,φ,hφ,hz⟩ := hD.tendsto_subseq' (x := fun n => K (y n)) he.frequently
  have h : Tendsto (fun n => residual K (y (φ n))) atTop (𝓝 x) := by
    simp only [hy]
    exact hx.comp hφ.tendsto_atTop
  have h' : Tendsto (fun n => y (φ n)) atTop (𝓝 (x + z)) := by
    simpa only [Function.comp_def, Pi.add_apply, residual_add] using h.add hz
  exact ⟨x + z,tendsto_nhds_unique ((residual K).continuous.continuousAt.tendsto.comp h') h⟩

include hk in
theorem residual_finite_cokernel :
    FiniteDimensional ℂ (E ⧸ LinearMap.range (residual K).toLinearMap) := by
  let N := LinearMap.range (residual K).toLinearMap
  letI : IsClosed (N : Set E) := residual_closed K hk
  let q := N.mkQ.mkContinuous 1 (fun x => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le N x)
  have hk' : IsCompactOperator K.toLinearMap := hk
  obtain ⟨D,hD,hd⟩ := hk'.image_closedBall_subset_compact 2
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds _ zero_lt_one, q '' D,
    hD.image q.continuous, ?_⟩
  rintro _ ⟨a,ha,rfl⟩
  have h : ‖a‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using ha
  obtain ⟨x,hx,hx'⟩ := Submodule.Quotient.norm_mk_lt a (show (0 : ℝ) < 1 by norm_num)
  have hxD : K x ∈ D := hd ⟨x,by rw [Metric.mem_closedBall,dist_zero_right]; linarith,rfl⟩
  have e : N.mkQ x = N.mkQ (K x) := (Submodule.Quotient.eq N).mpr ⟨x,rfl⟩
  exact ⟨K x,hxD,e.symm.trans hx⟩

include hk in
theorem finite_of_compact_representatives {H : Type} [AddCommGroup H] [Module ℂ H]
    (cls : E →ₗ[ℂ] H) (onto : Function.Surjective cls)
    (same : ∀ x, cls (K x) = cls x) : FiniteDimensional ℂ H := by
  let N := LinearMap.range (residual K).toLinearMap
  have h : N ≤ LinearMap.ker cls := by
    rintro _ ⟨x,rfl⟩
    change cls (x - K x) = 0
    rw [map_sub,same,sub_self]
  letI : FiniteDimensional ℂ (E ⧸ N) := residual_finite_cokernel K hk
  apply Module.Finite.of_surjective (N.liftQ cls h)
  intro x
  obtain ⟨y,rfl⟩ := onto x
  exact ⟨N.mkQ y,rfl⟩

end QHD.StacksBridge.Analytification
