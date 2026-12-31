import QHD.StacksBridge.AnalyticLineMontel

/-! # Compactness of both correction operators from scalar bounds

In degree one we first restrict the compact parameter space to the
closed locus where the assembled form is closed. In degree two there is
no condition on the assembled form. Thus compactness holds in the actual
space of smooth representatives in both degrees.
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

namespace Windows

variable {C} (W : C.Windows) [CompactSpace V] [T2Space V]

attribute [local instance] compactSpace_piece
attribute [local instance] Disc.compact_parameters

theorem compact_pairs [CompactSpace T] {a : T → C.sectionModule oneLaw ⊤}
    (h : C.LocalFamily oneLaw ⊤ a) :
    ∃ K : Set (LinearMap.range W.closedSample), IsCompact K ∧
      ∀ t (b : C.closedForms), b.val = a t → W.oneSpace b ∈ K := by
  let L : Set T := {t | C.derivative last_compatible ⊤ (a t) = 0}
  have hl : IsClosed L := by
    have e : L = {t | W.sample twoLaw (C.derivative last_compatible ⊤ (a t)) = 0} := by
      ext t
      change C.derivative last_compatible ⊤ (a t) = 0 ↔
        W.sample twoLaw (C.derivative last_compatible ⊤ (a t)) = 0
      constructor
      · intro ht
        have hz : (C.derivative last_compatible ⊤ (a t) :
            lineGlobal (C.smooth twoLaw)) = 0 := ht
        exact (congrArg (fun v : lineGlobal (C.smooth twoLaw) => W.sample twoLaw v) hz).trans
          (W.sample twoLaw).map_zero
      · intro ht
        exact W.sample_injective twoLaw (ht.trans (map_zero (W.sample twoLaw)).symm)
    rw [e]
    exact isClosed_eq (W.family_sample (C.family_derivative last_compatible h)) continuous_const
  letI : CompactSpace ↥L := isCompact_iff_compactSpace.mp hl.isCompact
  let F : ↥L → C.closedForms := fun t => ⟨a t.val,t.property⟩
  have hc : Continuous (fun t : ↥L => W.oneSpace (F t)) :=
    ((W.family_sample h).comp continuous_subtype_val).subtype_mk
      (fun t => (W.oneSpace (F t)).property)
  refine ⟨Set.range (fun t : ↥L => W.oneSpace (F t)),isCompact_range hc,?_⟩
  intro t b e
  have ht : t ∈ L := by
    change C.derivative last_compatible ⊤ (a t) = 0
    rw [← e]
    exact b.property
  exact ⟨⟨t,ht⟩,congrArg W.oneSpace (show F ⟨t,ht⟩ = b from Subtype.ext e.symm)⟩

theorem compact_top [CompactSpace T] {a : T → C.sectionModule twoLaw ⊤}
    (h : C.LocalFamily twoLaw ⊤ a) :
    IsCompact (Set.range (fun t => W.twoSpace (a t))) :=
  isCompact_range ((W.family_sample h).subtype_mk (fun t => (W.twoSpace (a t)).property))

/-- A compact image of the closed unit ball gives compactness of the operator:
    its preimage contains the open unit ball, hence is a neighbourhood of zero. -/
private theorem isCompactOperator_of_image_closedBall_subset_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E →ₗ[ℂ] F) {K : Set F} (hK : IsCompact K)
    (hsub : f '' Metric.closedBall (0 : E) (1 : ℝ) ⊆ K) :
    IsCompactOperator f := by
  refine ⟨K, hK, ?_⟩
  have hε : (0 : ℝ) < (1 : ℝ) := by norm_num
  apply Filter.mem_of_superset (Metric.ball_mem_nhds (0 : E) hε)
  intro x hx
  exact hsub ⟨x, Metric.ball_subset_closedBall hx, rfl⟩

variable (p : Weights U)

include p

theorem one_of_bounds (D : ∀ i, C.Disc (U i)) {γ : C.OneSolver U} (h : C.SolvesOne γ)
    (bound : ∀ j i, ∃ m : ℝ, ∀ x : C.closedForms, ‖W.oneSpace x‖ ≤ 1 →
      ((D i).shrink (inf_le_right : U j ⊓ U i ≤ U i)).Bounded
        (C.delta zeroLaw U (γ x) j i) m) :
    FiniteDimensional ℂ ((analyticH (V := V) 1).obj M) := by
  classical
  choose m hm using bound
  let F (j i : ι) := (D i).shrink (inf_le_right : U j ⊓ U i ≤ U i)
  let Y := ∀ j i, (F j i).Parameters (m j i)
  let c (t : Y) : C.pairs zeroLaw U := fun j i => (F j i).realize (t j i)
  have hc (j i : ι) : C.LocalFamily zeroLaw (U j ⊓ U i) (fun t => c t j i) :=
    (F j i).realized_family (fun t : Y => t j i)
      ((continuous_apply i).comp (continuous_apply j))
  let z (t : Y) : C.single oneLaw U :=
    C.dSingle first_compatible U (C.insertPair p zeroLaw (c t))
  have hz (i : ι) : C.LocalFamily oneLaw (U i) (fun t => z t i) :=
    C.family_derivative first_compatible
      (C.family_mix p (B := U i) (fun t j => c t j i) (fun j => hc j i))
  have hl := C.family_insert p (a := z) hz
  obtain ⟨K,hK,contains⟩ := W.compact_pairs hl
  apply W.one_finite p γ
  refine isCompactOperator_of_image_closedBall_subset_compact
    (E := ↥W.closedSample.range) (F := ↥W.closedSample.range)
    (f := W.sampledOne p γ) (K := K) hK ?_
  rintro _ ⟨y,hy,rfl⟩
  let x := W.oneSpace.symm y
  have hx : ‖W.oneSpace x‖ ≤ 1 := by
    rw [show W.oneSpace x = y from W.oneSpace.apply_symm_apply _]
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hy
  choose t ht using fun j i => (F j i).realizes (C.closed_pairs h x j i) (hm j i x hx)
  have e : c t = C.delta zeroLaw U (γ x) := funext fun j => funext (ht j)
  change W.oneSpace (C.adjustOne p γ x) ∈ K
  refine contains t (C.adjustOne p γ x) ?_
  symm
  apply C.insert_restrictions
  intro i
  unfold z
  rw [e,C.adjustOne_local p h] <;> rfl

theorem two_of_bounds (D : ∀ i, C.Disc (U i)) {γ : C.TwoSolver U} {β : C.OverlapSolver U}
    (h : C.SolvesTwo γ) (b : C.SolvesOverlaps γ β)
    (bound : ∀ k j i, ∃ m : ℝ, ∀ x : C.sectionModule twoLaw ⊤, ‖W.twoSpace x‖ ≤ 1 →
      ((D i).shrink (inf_le_right.trans inf_le_right : U k ⊓ (U j ⊓ U i) ≤ U i)).Bounded
        (C.deltaPair zeroLaw U (β x) k j i) m) :
    FiniteDimensional ℂ ((analyticH (V := V) 2).obj M) := by
  classical
  choose m hm using bound
  let F (k j i : ι) := (D i).shrink
    (inf_le_right.trans inf_le_right : U k ⊓ (U j ⊓ U i) ≤ U i)
  let Y := ∀ k j i, (F k j i).Parameters (m k j i)
  let c (t : Y) : C.triples zeroLaw U := fun k j i => (F k j i).realize (t k j i)
  have hc (k j i : ι) : C.LocalFamily zeroLaw (U k ⊓ (U j ⊓ U i)) (fun t => c t k j i) :=
    (F k j i).realized_family (fun t : Y => t k j i)
      ((continuous_apply i).comp ((continuous_apply j).comp (continuous_apply k)))
  let v (t : Y) : C.pairs oneLaw U :=
    C.dPair first_compatible U (C.insertTriple p zeroLaw (c t))
  have hv (j i : ι) : C.LocalFamily oneLaw (U j ⊓ U i) (fun t => v t j i) :=
    C.family_derivative first_compatible
      (C.family_mix p (B := U j ⊓ U i) (fun t k => c t k j i) (fun k => hc k j i))
  let z (t : Y) : C.single twoLaw U :=
    C.dSingle last_compatible U (C.insertPair p oneLaw (v t))
  have hz (i : ι) : C.LocalFamily twoLaw (U i) (fun t => z t i) :=
    C.family_derivative last_compatible
      (C.family_mix p (B := U i) (fun t j => v t j i) (fun j => hv j i))
  have hl := C.family_insert p (a := z) hz
  apply W.two_finite p γ β
  apply (isCompactOperator_iff_image_closedBall_subset_compact _ (show (0 : ℝ) < 1 by norm_num)).mpr
  refine ⟨_,W.compact_top hl,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  let x := W.twoSpace.symm y
  have hx : ‖W.twoSpace x‖ ≤ 1 := by
    rw [show W.twoSpace x = y from W.twoSpace.apply_symm_apply _]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hy
  choose t ht using fun k j i =>
    (F k j i).realizes (C.closed_triples (γ x) (β x) (b x) k j i) (hm k j i x hx)
  have e : c t = C.deltaPair zeroLaw U (β x) := funext fun k => funext fun j => funext (ht k j)
  refine ⟨t,congrArg W.twoSpace ?_⟩
  change C.insert p twoLaw (z t) = C.adjustTwo p γ β x
  apply C.insert_restrictions
  intro i
  unfold z v
  rw [e,C.adjustTwo_local p h b] <;> rfl

end Windows

end LineCover

end QHD.StacksBridge.Analytification
