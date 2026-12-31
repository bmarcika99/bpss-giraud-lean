import QHD.StacksBridge.AnalyticLineCompact
import QHD.StacksBridge.AnalyticBallPrimitives

/-! # Transport of uniform bounds on compact subcharts -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
    {M : _root_.Modules (holoSpace V)} {A B D : Opens V}

open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace LineCover

variable (C : LineCover M) [IsManifold 𝓘(ℂ,CPlane) ∞ V]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]
  {R : SmoothLaw E} {S : SmoothLaw F}
  {ι : Type} [Fintype ι] {U : ι → Opens V}

open Filter IsManifold
attribute [local instance] real_surface
variable {T : Type} [TopologicalSpace T]
variable {X : Type} [AddCommGroup X] [Module ℂ X] {P : X → Prop}

def atPoint (R : SmoothLaw E) (i y : V) (hi : y ∈ C.dom i) : E →ₗ[ℂ] E :=
  (R.pull (chartJac i y y)).comp
    ((C.changeOfFrame i y).val ⟨y,C.mem y,hi⟩ • LinearMap.id)

def fromPoint (R : SmoothLaw E) (i y : V) (hi : y ∈ C.dom i) : E →ₗ[ℂ] E :=
  (C.changeOfFrame y i).val ⟨y,hi,C.mem y⟩ • R.pull (chartJac y i y)

theorem point_left (R : SmoothLaw E) {i y : V} (hi : y ∈ C.dom i)
    (hs : y ∈ (surfaceChart i).source) (u : E) :
    C.fromPoint R i y hi (C.atPoint R i y hi u) = u := by
  have hy := mem_chart_source CPlane y
  change (C.changeOfFrame y i).val ⟨y,hi,C.mem y⟩ • R.pull (chartJac y i y)
    (R.pull (chartJac i y y) ((C.changeOfFrame i y).val ⟨y,C.mem y,hi⟩ • u)) = u
  rw [R.comp,chartJac_comp hy hs hy,chartJac_self hy,R.ident,smul_smul,
    C.change_comp (C.mem y) hi (C.mem y),C.change_self]
  exact one_smul ℂ _

theorem point_right (R : SmoothLaw E) {i y : V} (hi : y ∈ C.dom i)
    (hs : y ∈ (surfaceChart i).source) (u : E) :
    C.atPoint R i y hi (C.fromPoint R i y hi u) = u := by
  have hy := mem_chart_source CPlane y
  change R.pull (chartJac i y y) ((C.changeOfFrame i y).val ⟨y,C.mem y,hi⟩ •
    ((C.changeOfFrame y i).val ⟨y,hi,C.mem y⟩ • R.pull (chartJac y i y) u)) = u
  rw [smul_smul,C.change_comp hi (C.mem y) hi,C.change_self]
  change R.pull _ ((1 : ℂ) • R.pull _ u) = u
  rw [one_smul,R.comp,chartJac_comp hs hy hs,chartJac_self hs,R.ident]

theorem view_sub {i y : V} (h : y ∈ B) (k : y ∈ C.dom i) (a b : C.sectionModule R B) :
    C.view R i y h k (a-b) = C.view R i y h k a - C.view R i y h k b :=
  map_sub (C.atPoint R i y k) ((show C.sections R B from a).val ⟨y,h⟩)
    ((show C.sections R B from b).val ⟨y,h⟩)

def TwoVectors (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∃ e f : E, ∀ u : E, ∃ a b : ℂ, ‖a‖ ≤ ‖u‖ ∧ ‖b‖ ≤ ‖u‖ ∧ a • e + b • f = u

theorem two_scalar : TwoVectors ℂ :=
  ⟨1,0,fun u => ⟨u,0,le_rfl,by simp,by simp⟩⟩

theorem two_plane : TwoVectors CPlane :=
  ⟨axisX,axisY,fun u => ⟨u.1,u.2,norm_fst_le u,norm_snd_le u,axes_expand u⟩⟩

namespace Disc

variable {C} (G : C.Disc B)

def Bound (P : X → Prop) (a : X → C.sectionModule R B) : Prop :=
  ∃ N : ℝ, 0 ≤ N ∧ ∀ x, P x → ∀ y (hy : y ∈ B),
    ‖C.view R G.center y hy (G.frame hy) (a x)‖ ≤ N

theorem bound_res {a : X → C.sectionModule R B} (h : G.Bound P a) (k : A ≤ B) :
    (G.shrink k).Bound P (fun x => C.restrict R k (a x)) := by
  obtain ⟨N,hN,he⟩ := h
  exact ⟨N,hN,fun x hx y hy => he x hx y (k hy)⟩

theorem bound_sub {a b : X → C.sectionModule R B} (h : G.Bound P a) (k : G.Bound P b) :
    G.Bound P (fun x => a x - b x) := by
  obtain ⟨N,hN,hn⟩ := h
  obtain ⟨L,hL,hl⟩ := k
  refine ⟨N+L,add_nonneg hN hL,fun x hx y hy => ?_⟩
  rw [C.view_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hn x hx y hy) (hl x hx y hy))

theorem bound_add {a b : X → C.sectionModule R B} (h : G.Bound P a) (k : G.Bound P b) :
    G.Bound P (fun x => a x + b x) := by
  obtain ⟨N,hN,hn⟩ := h
  obtain ⟨L,hL,hl⟩ := k
  refine ⟨N+L,add_nonneg hN hL,fun x hx y hy => ?_⟩
  rw [C.view_add]
  exact (norm_add_le _ _).trans (add_le_add (hn x hx y hy) (hl x hx y hy))

theorem bound_scalar {a : X → C.sectionModule zeroLaw B} (h : G.Bound P a) :
    ∃ m : ℝ, ∀ x, P x → G.Bounded (a x) m := by
  obtain ⟨N,_,hn⟩ := h
  exact ⟨N,fun x hx y => hn x hx y.val y.property⟩

def constantSection (R : SmoothLaw E) (v : E) : C.sectionModule R B :=
  C.inFrame G.frame (smoothFromChart R G.center B (fun _ => v) G.chart
    (fun _ _ => contDiffAt_const))

variable (H : C.Disc D)

theorem transition_bound [CompactSpace V] {K : Set V} (hk : IsClosed K)
    (k : K ⊆ (B : Set V)) (l : K ⊆ (D : Set V)) (R : SmoothLaw E) (v : E) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ y (hy : y ∈ K),
      ‖C.atPoint R H.center y (H.frame (l hy))
        (C.fromPoint R G.center y (G.frame (k hy)) v)‖ ≤ m := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hk.isCompact
  have hc := C.continuous_view (i := H.center) (fun u : K => u.val) continuous_subtype_val
    (fun u => k u.property) (fun u => H.frame (l u.property))
    (fun u => H.chart u.val (l u.property)) (G.constantSection R v)
  obtain ⟨m,hm⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 0 m,le_max_left _ _,fun y hy => (hm ⟨y,hy⟩ (Set.mem_univ _)).trans (le_max_right _ _)⟩

theorem bound_transfer [CompactSpace V] (he : TwoVectors E) {a : X → C.sectionModule R B}
    (h : G.Bound P a) (k : A ≤ B) (l : A ≤ D)
    (k' : closure (A : Set V) ⊆ (B : Set V))
    (l' : closure (A : Set V) ⊆ (D : Set V)) :
    (H.shrink l).Bound P (fun x => C.restrict R k (a x)) := by
  obtain ⟨e,f,hv⟩ := he
  obtain ⟨N,hN,hn⟩ := h
  obtain ⟨s,hs,h₁⟩ := G.transition_bound H isClosed_closure k' l' R e
  obtain ⟨t,ht,h₂⟩ := G.transition_bound H isClosed_closure k' l' R f
  refine ⟨N*s+N*t,add_nonneg (mul_nonneg hN hs) (mul_nonneg hN ht),?_⟩
  intro x hx y hy
  let u := C.view R G.center y (k hy) (G.frame (k hy)) (a x)
  let L := (C.atPoint R H.center y (H.frame (l hy))).comp
    (C.fromPoint R G.center y (G.frame (k hy)))
  have eq : C.view R H.center y hy (H.frame (l hy)) (C.restrict R k (a x)) = L u :=
    congrArg (C.atPoint R H.center y (H.frame (l hy)))
      (C.point_left R (G.frame (k hy)) (G.chart y (k hy))
        ((show C.sections R B from a x).val ⟨y,k hy⟩)).symm
  obtain ⟨c,d,hc,hd,hu⟩ := hv u
  have hu' : ‖u‖ ≤ N := hn x hx y (k hy)
  change ‖C.view R H.center y hy (H.frame (l hy)) (C.restrict R k (a x))‖ ≤ _
  rw [eq,← hu,map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul (hc.trans hu') (h₁ y (subset_closure hy)) (norm_nonneg _) hN)
    (mul_le_mul (hd.trans hu') (h₂ y (subset_closure hy)) (norm_nonneg _) hN)

end Disc

end LineCover

end QHD.StacksBridge.Analytification
