import QHD.StacksBridge.AnalyticChartPrimitives

/-! # Local solvers for the unit balls used in the compactness proof -/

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

theorem smaller_open [CompactSpace V] [T2Space V] {y : V} (hy : y ∈ B) :
    ∃ D : Opens V, y ∈ D ∧ closure (D : Set V) ⊆ (B : Set V) := by
  obtain ⟨W,ho,hw,hc⟩ := normal_exists_closure_subset
    (show IsClosed ({y} : Set V) from isClosed_singleton) B.isOpen
    (Set.singleton_subset_iff.mpr hy)
  exact ⟨⟨W,ho⟩,hw (Set.mem_singleton y),hc⟩

theorem finite_shrinking [CompactSpace V] [T2Space V]
    (B : V → Opens V) (hb : ∀ y, y ∈ B y) :
    ∃ (s : Finset V) (U : ↥s → Opens V),
      (∀ i, closure (U i : Set V) ⊆ (B i.val : Set V)) ∧ ∀ x : V, ∃ i, x ∈ U i := by
  classical
  choose D hd hc using fun y => smaller_open (hb y)
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover (fun y => (D y : Set V))
    (fun y => (D y).isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y,hd y⟩)
  refine ⟨s,fun i => D i.val,fun i => hc i.val,fun y => ?_⟩
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (h (Set.mem_univ y))
  obtain ⟨hxs,hy⟩ := Set.mem_iUnion.mp hx
  exact ⟨⟨x,hxs⟩,hy⟩

namespace Windows

variable {C} (W : C.Windows) [CompactSpace V] [T2Space V]

attribute [local instance] compactSpace_piece

def insideOpen (i : ↥W.indices) : Opens V :=
  ⟨interior (W.compact i),isOpen_interior⟩

def insideChart (i : ↥W.indices) : C.Disc (W.insideOpen i) :=
  ⟨i.val,fun _ hy => (W.inside i (interior_subset hy)).1,
    fun _ hy => (W.inside i (interior_subset hy)).2⟩

theorem inside_estimate (i : ↥W.indices) (R : SmoothLaw E) (a : C.sectionModule R ⊤)
    (y : V) (hy : y ∈ W.insideOpen i) :
    ‖C.view R i.val y hy ((W.insideChart i).frame hy)
      (C.restrict R (le_top : W.insideOpen i ≤ ⊤) a)‖ ≤ ‖W.sample R a‖ := by
  let z : W.compact i := ⟨y,interior_subset hy⟩
  have e : C.view R i.val y hy ((W.insideChart i).frame hy)
      (C.restrict R (le_top : W.insideOpen i ≤ ⊤) a) = W.onWindow R i a z :=
    (W.onWindow_eq R i a z).symm
  rw [e]
  exact ((W.sample R a i).norm_coe_le_norm z).trans (norm_le_pi_norm (W.sample R a) i)

def unitOne (x : C.closedForms) : Prop := ‖W.oneSpace x‖ ≤ 1

def unitTwo (x : C.sectionModule twoLaw ⊤) : Prop := ‖W.twoSpace x‖ ≤ 1

theorem small_one (y : V) :
    ∃ (A : Opens V) (D : C.Disc A) (g : C.closedForms →ₗ[ℂ] C.sectionModule zeroLaw A),
      y ∈ A ∧ D.Bound W.unitOne g ∧
        ∀ x, C.derivative first_compatible A (g x) =
          C.restrict oneLaw (le_top : A ≤ ⊤) x.val := by
  obtain ⟨i,hi⟩ := W.cover y
  let B := W.insideOpen i
  let a := (C.restrict oneLaw (le_top : B ≤ ⊤)).comp C.closedForms.subtype
  have h : (W.insideChart i).Bound W.unitOne a :=
    ⟨1,zero_le_one,fun x hx w hw => (W.inside_estimate i oneLaw x.val w hw).trans hx⟩
  have hc (x : C.closedForms) : C.derivative last_compatible B (a x) = 0 := by
    have e : C.derivative last_compatible ⊤ x.val = 0 := x.property
    change C.derivative last_compatible B (C.restrict oneLaw le_top x.val) = 0
    rw [C.derivative_res,e,map_zero]
  obtain ⟨A,k,g,hy,hg,he⟩ := (W.insideChart i).solve_one a hc h y hi
  exact ⟨A,(W.insideChart i).shrink k,g,hy,hg,he⟩

theorem small_two (y : V) :
    ∃ (A : Opens V) (D : C.Disc A) (g : C.sectionModule twoLaw ⊤ →ₗ[ℂ] C.sectionModule oneLaw A),
      y ∈ A ∧ D.Bound W.unitTwo g ∧
        ∀ x, C.derivative last_compatible A (g x) =
          C.restrict twoLaw (le_top : A ≤ ⊤) x := by
  obtain ⟨i,hi⟩ := W.cover y
  let a := C.restrict twoLaw (le_top : W.insideOpen i ≤ ⊤)
  have h : (W.insideChart i).Bound W.unitTwo a :=
    ⟨1,zero_le_one,fun x hx w hw => (W.inside_estimate i twoLaw x w hw).trans hx⟩
  obtain ⟨A,k,g,hy,hg,he⟩ := (W.insideChart i).solve_two a h y hi
  exact ⟨A,(W.insideChart i).shrink k,g,hy,hg,he⟩

include W in
theorem finite_one : FiniteDimensional ℂ ((analyticH (V := V) 1).obj M) := by
  classical
  choose B D g hb hg he using W.small_one
  obtain ⟨s,U,hU,cover⟩ := finite_shrinking B hb
  obtain ⟨p⟩ := weights_nonempty cover
  have l (i : ↥s) : U i ≤ B i.val := fun _ h => hU i (subset_closure h)
  let γ : C.OneSolver U := LinearMap.pi fun i => (C.restrict zeroLaw (l i)).comp (g i.val)
  have h : C.SolvesOne γ := by
    intro x i
    change C.derivative first_compatible (U i) (C.restrict zeroLaw (l i) (g i.val x)) = _
    rw [C.derivative_res,he] <;> rfl
  apply W.one_of_bounds p (fun i => (D i.val).shrink (l i)) h
  intro j i
  let A := U j ⊓ U i
  have k : A ≤ U i := inf_le_right
  have t : A ≤ U j := inf_le_left
  have hi := ((D i.val).shrink (l i)).bound_res ((D i.val).bound_res (hg i.val) (l i)) k
  have hj := (D j.val).bound_transfer (D i.val) two_scalar (hg j.val)
    (t.trans (l j)) (k.trans (l i))
    ((closure_mono (show (A : Set V) ⊆ (U j : Set V) from t)).trans (hU j))
    ((closure_mono (show (A : Set V) ⊆ (U i : Set V) from k)).trans (hU i))
  exact Disc.bound_scalar _ (Disc.bound_sub _ hi hj)

end Windows

end LineCover

end QHD.StacksBridge.Analytification
