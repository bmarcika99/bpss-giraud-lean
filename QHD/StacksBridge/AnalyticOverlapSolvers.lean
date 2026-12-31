import QHD.StacksBridge.AnalyticLocalSolvers

/-! # A common refinement for the second family of primitives

Choose a smaller cover Uᵢ with closures in the domains Bᵢ of the
primitives. At y in Uᵢ and for each j do one of two things. If y is
in Bⱼ solve the difference locally on Bᵢ ∩ Bⱼ. Otherwise work off the
closure of Uⱼ. Intersect these finitely many neighborhoods and shrink
once more. Each ordered pair primitive now extends past the closure
of the second member of the pair. This also supplies the bounds on
triple intersections, in any of the three chosen frames.
-/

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

namespace Windows

variable {C} (W : C.Windows) [CompactSpace V] [T2Space V]

attribute [local instance] compactSpace_piece

abbrev TopInput (C : LineCover M) := C.sectionModule twoLaw ⊤

abbrev OverlapPrimitive (C : LineCover M) (A : Opens V) :=
  TopInput C →ₗ[ℂ] C.sectionModule zeroLaw A

theorem solve_near_pair {B D U : Opens V} (G : C.Disc B) (H : C.Disc D)
    (g : TopInput C →ₗ[ℂ] C.sectionModule oneLaw B) (f : TopInput C →ₗ[ℂ] C.sectionModule oneLaw D)
    (hg : G.Bound W.unitTwo g) (hf : H.Bound W.unitTwo f)
    (eg : ∀ x, C.derivative last_compatible B (g x) = C.restrict twoLaw le_top x)
    (ef : ∀ x, C.derivative last_compatible D (f x) = C.restrict twoLaw le_top x)
    (cl : closure (U : Set V) ⊆ (D : Set V)) (y : V) (hy : y ∈ B) :
    ∃ (L : Opens V) (k : L ≤ B) (b : OverlapPrimitive C L), y ∈ L ∧
      (G.shrink k).Bound W.unitTwo b ∧
      ∀ (T : Opens V) (t : T ≤ L) (_ : T ≤ U) (l : T ≤ D) (x : TopInput C),
        C.derivative first_compatible T (C.restrict zeroLaw t (b x)) =
          C.restrict oneLaw (t.trans k) (g x) - C.restrict oneLaw l (f x) := by
  by_cases hd : y ∈ D
  · obtain ⟨A,ha,hA⟩ := smaller_open (show y ∈ B ⊓ D from ⟨hy,hd⟩)
    have k : A ≤ B := fun _ h => (hA (subset_closure h)).1
    have l : A ≤ D := fun _ h => (hA (subset_closure h)).2
    let a := (C.restrict oneLaw k).comp g - (C.restrict oneLaw l).comp f
    have h₁ := G.bound_res hg k
    have h₂ := H.bound_transfer G two_plane hf l k
      (fun _ hw => (hA hw).2) (fun _ hw => (hA hw).1)
    have hb : (G.shrink k).Bound W.unitTwo a := (G.shrink k).bound_sub h₁ h₂
    have hc (x : TopInput C) : C.derivative last_compatible A (a x) = 0 := by
      change C.derivative last_compatible A
        (C.restrict oneLaw k (g x) - C.restrict oneLaw l (f x)) = 0
      rw [map_sub,C.derivative_res,C.derivative_res,eg,ef,
        C.restrict_restrict,C.restrict_restrict,sub_self]
    obtain ⟨L,u,b,hL,hb',e⟩ := (G.shrink k).solve_one a hc hb y ha
    refine ⟨L,u.trans k,b,hL,hb',?_⟩
    intro T t _ l' x
    rw [C.derivative_res,e]
    change C.restrict oneLaw t (C.restrict oneLaw u
      (C.restrict oneLaw k (g x) - C.restrict oneLaw l (f x))) = _
    rw [map_sub,map_sub] <;> rfl
  · let O : Opens V := ⟨(closure (U : Set V))ᶜ,isClosed_closure.isOpen_compl⟩
    let L := B ⊓ O
    have k : L ≤ B := inf_le_left
    refine ⟨L,k,0,⟨hy,fun h => hd (cl h)⟩,?_,?_⟩
    · refine ⟨0,le_rfl,fun x _ v hv => ?_⟩
      change ‖C.atPoint zeroLaw G.center v (G.frame (k hv)) 0‖ ≤ 0
      rw [map_zero,norm_zero]
    · intro T t u l x
      apply Subtype.ext
      funext v
      exact False.elim ((t v.property).2 (subset_closure (u v.property)))

theorem solve_near_all (B U : ι → Opens V) (F : ∀ i, C.Disc (B i))
    (g : ∀ i, TopInput C →ₗ[ℂ] C.sectionModule oneLaw (B i))
    (hg : ∀ i, (F i).Bound W.unitTwo (g i))
    (eg : ∀ i x, C.derivative last_compatible (B i) (g i x) = C.restrict twoLaw le_top x)
    (cl : ∀ i, closure (U i : Set V) ⊆ (B i : Set V)) (y : V) (i : ι) (hy : y ∈ U i) :
    ∃ (A : Opens V) (k : A ≤ U i) (b : ι → OverlapPrimitive C A), y ∈ A ∧
      (∀ j, ((F i).shrink (show A ≤ B i from fun _ h =>
        cl i (subset_closure (k h)))).Bound W.unitTwo (b j)) ∧
      ∀ (j : ι) (T : Opens V) (t : T ≤ A) (_ : T ≤ U j)
          (l : T ≤ B i) (m : T ≤ B j) (x : TopInput C),
        C.derivative first_compatible T (C.restrict zeroLaw t (b j x)) =
          C.restrict oneLaw l (g i x) - C.restrict oneLaw m (g j x) := by
  classical
  choose L k b hL hb e using fun j => W.solve_near_pair (F i) (F j)
    (g i) (g j) (hg i) (hg j) (eg i) (eg j) (cl j) y (cl i (subset_closure hy))
  let O : Opens V := ⟨⋂ j, (L j : Set V),isOpen_iInter_of_finite (fun j => (L j).isOpen)⟩
  let A := U i ⊓ O
  have t (j : ι) : A ≤ L j := fun _ h => Set.mem_iInter.mp h.2 j
  refine ⟨A,inf_le_left,fun j => (C.restrict zeroLaw (t j)).comp (b j),
    ⟨hy,Set.mem_iInter.mpr hL⟩,?_,?_⟩
  · intro j
    exact ((F i).shrink (k j)).bound_res (hb j) (t j)
  · intro j T u v l m x
    exact e j T (u.trans (t j)) v m x

include W in
theorem finite_two : FiniteDimensional ℂ ((analyticH (V := V) 2).obj M) := by
  classical
  choose B D g hb hg he using W.small_two
  obtain ⟨s,U,hU,cover⟩ := finite_shrinking B hb
  choose i hi using cover
  choose A k b ha hba eq using fun y => W.solve_near_all
    (fun j : ↥s => B j.val) U (fun j => D j.val) (fun j => g j.val)
    (fun j => hg j.val) (fun j => he j.val) hU y (i y) (hi y)
  obtain ⟨t,Z,hZ,cov⟩ := finite_shrinking A ha
  obtain ⟨p⟩ := weights_nonempty cov
  have l (y : V) : A y ≤ B (i y).val :=
    fun _ h => hU (i y) (subset_closure (k y h))
  have r (j : ↥t) : Z j ≤ A j.val := fun _ h => hZ j (subset_closure h)
  let F (j : ↥t) := (D (i j.val).val).shrink (l j.val)
  let γ : C.TwoSolver Z := LinearMap.pi fun j =>
    (C.restrict oneLaw ((r j).trans (l j.val))).comp (g (i j.val).val)
  let β : C.OverlapSolver Z := LinearMap.pi fun j => LinearMap.pi fun u =>
    (C.restrict zeroLaw ((inf_le_right : Z j ⊓ Z u ≤ Z u).trans (r u))).comp (b u.val (i j.val))
  have h : C.SolvesTwo γ := by
    intro x j
    change C.derivative last_compatible _ (C.restrict oneLaw
      ((r j).trans (l j.val)) (g (i j.val).val x)) = _
    rw [C.derivative_res,he] <;> rfl
  have e : C.SolvesOverlaps γ β := by
    intro x
    funext j u
    have v : Z j ⊓ Z u ≤ Z u := inf_le_right
    have w : Z j ⊓ Z u ≤ Z j := inf_le_left
    exact eq u.val (i j.val) _ (v.trans (r u)) (w.trans ((r j).trans (k j.val)))
      (v.trans ((r u).trans (l u.val))) (w.trans ((r j).trans (l j.val))) x
  apply W.two_of_bounds p (fun u => (F u).shrink (r u)) h e
  intro o j u
  let Q := Z o ⊓ (Z j ⊓ Z u)
  have m : Q ≤ Z u := inf_le_right.trans inf_le_right
  have n : Q ≤ Z j := inf_le_right.trans inf_le_left
  let H := (F u).shrink (m.trans (r u))
  have a₁ := (F u).bound_res (hba u.val (i j.val)) (m.trans (r u))
  have a₂ := (F u).bound_res (hba u.val (i o.val)) (m.trans (r u))
  have a₃ := (F j).bound_transfer (F u) two_scalar (hba j.val (i o.val))
    (n.trans (r j)) (m.trans (r u))
    ((closure_mono (show (Q : Set V) ⊆ (Z j : Set V) from n)).trans (hZ j))
    ((closure_mono (show (Q : Set V) ⊆ (Z u : Set V) from m)).trans (hZ u))
  exact H.bound_scalar (H.bound_add (H.bound_sub a₁ a₂) a₃)

end Windows

end LineCover

end QHD.StacksBridge.Analytification
