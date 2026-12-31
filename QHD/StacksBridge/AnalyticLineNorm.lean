import QHD.StacksBridge.AnalyticLineCocycles
import Mathlib.Topology.ContinuousMap.Compact

/-! # A norm from finitely many compact subcharts

Realize the global sections as a subspace of a finite product of spaces
of continuous functions. The range carries its subspace norm. A limit
in the ambient Banach space is only used when it lies in the range.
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

open IsManifold

structure Windows (C : LineCover M) where
  indices : Finset V
  compact : ↥indices → Set V
  closed : ∀ i, IsClosed (compact i)
  inside : ∀ i, compact i ⊆ (C.dom i.val : Set V) ∩ (surfaceChart i.val).source
  cover : ∀ y : V, ∃ i, y ∈ interior (compact i)

theorem windows_nonempty [CompactSpace V] [T2Space V] : Nonempty C.Windows := by
  classical
  have aux (x : V) : ∃ U : Set V, IsOpen U ∧ x ∈ U ∧
      closure U ⊆ (C.dom x : Set V) ∩ (surfaceChart x).source := by
    obtain ⟨U,hU,hx,hs⟩ := normal_exists_closure_subset
      (show IsClosed ({x} : Set V) from isClosed_singleton)
      ((C.dom x).isOpen.inter (surfaceChart x).open_source)
      (Set.singleton_subset_iff.mpr ⟨C.mem x,mem_chart_source CPlane x⟩)
    exact ⟨U,hU,hx (Set.mem_singleton x),hs⟩
  choose U ho hu hs using aux
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x⟩)
  refine ⟨⟨s,fun i => closure (U i.val),fun _ => isClosed_closure,fun i => hs i.val,?_⟩⟩
  intro y
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (h (Set.mem_univ y))
  obtain ⟨hxs,hy⟩ := Set.mem_iUnion.mp hx
  exact ⟨⟨x,hxs⟩,interior_maximal subset_closure (ho x) hy⟩

namespace Windows

variable {C} (W : C.Windows)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E] (R : SmoothLaw E)

theorem compactSpace_piece [CompactSpace V] (i : ↥W.indices) : CompactSpace ↥(W.compact i) :=
  isCompact_iff_compactSpace.mp (W.closed i).isCompact

attribute [local instance] compactSpace_piece

abbrev WindowSpace (W : C.Windows) (E : Type) [TopologicalSpace E] :=
  ∀ i : ↥W.indices, ContinuousMap ↥(W.compact i) E

def onWindow (i : ↥W.indices) (a : lineGlobal (C.smooth R)) :
    ContinuousMap ↥(W.compact i) E := by
  let b := C.readLine (R := R) (B := ⊤) i.val a
  let read := readSmooth R b.val i.val
  have chart : ContinuousOn (fun y => read (surfaceChart i.val y)) (W.compact i) := by
    intro y hy
    obtain ⟨hd,hc⟩ := W.inside i hy
    have e : y ∈ (⊤ : Opens V) ⊓ C.dom i.val := ⟨trivial,hd⟩
    exact ((b.property i.val y e hc).continuousAt.comp
      ((surfaceChart i.val).continuousOn.continuousAt
        ((surfaceChart i.val).open_source.mem_nhds hc))).continuousWithinAt
  exact ⟨fun y => read (surfaceChart i.val y.val),continuousOn_iff_continuous_restrict.mp chart⟩

theorem onWindow_eq (i : ↥W.indices) (a : lineGlobal (C.smooth R)) (y : W.compact i) :
    W.onWindow R i a y = R.pull (chartJac i.val y.val y.val)
      ((C.readLine (R := R) (B := ⊤) i.val a).val ⟨y.val,trivial,(W.inside i y.property).1⟩) := by
  have hy : y.val ∈ (⊤ : Opens V) ⊓ C.dom i.val :=
    ⟨trivial,(W.inside i y.property).1⟩
  exact readSmooth_at R (C.readLine (R := R) (B := ⊤) i.val a).val
    (W.inside i y.property).2 hy

def sample : lineGlobal (C.smooth R) →ₗ[ℂ] W.WindowSpace E where
  toFun a i := W.onWindow R i a
  map_add' a b := by
    funext i
    apply ContinuousMap.ext
    intro y
    change W.onWindow R i (a+b) y = W.onWindow R i a y + W.onWindow R i b y
    have e : C.readLine (R := R) (B := ⊤) i.val (a+b) =
        C.readLine (R := R) (B := ⊤) i.val a + C.readLine (R := R) (B := ⊤) i.val b :=
      Subtype.ext (funext fun _ => smul_add _ _ _)
    rw [W.onWindow_eq,W.onWindow_eq,W.onWindow_eq,e]
    exact map_add _ _ _
  map_smul' c a := by
    funext i
    apply ContinuousMap.ext
    intro y
    change W.onWindow R i (c • a) y = c • W.onWindow R i a y
    have e : C.readLine (R := R) (B := ⊤) i.val (c • a) =
        c • C.readLine (R := R) (B := ⊤) i.val a := by
      apply Subtype.ext
      funext t
      exact smul_comm ((C.changeOfFrame i.val t.val).val ⟨t.val,C.mem t.val,t.property.2⟩)
        c ((show C.sections R ⊤ from a).val ⟨t.val,t.property.1⟩)
    rw [W.onWindow_eq,W.onWindow_eq,e]
    exact map_smul _ _ _

theorem recover (i : ↥W.indices) (a : lineGlobal (C.smooth R)) (y : W.compact i) :
    (C.changeOfFrame y.val i.val).val ⟨y.val,(W.inside i y.property).1,C.mem y.val⟩ •
      R.pull (chartJac y.val i.val y.val) (W.sample R a i y) =
        (show C.sections R ⊤ from a).val ⟨y.val,trivial⟩ := by
  have hs := mem_chart_source CPlane y.val
  have h := W.inside i y.property
  change (C.changeOfFrame y.val i.val).val ⟨y.val,h.1,C.mem y.val⟩ •
    R.pull (chartJac y.val i.val y.val) (W.onWindow R i a y) = _
  rw [W.onWindow_eq,R.comp,chartJac_comp hs h.2 hs,chartJac_self hs,R.ident]
  let b : C.sections R ⊤ := a
  exact (C.localValue_switch b.val trivial (C.mem y.val) h.1).trans
    (C.localValue_self b.val ⟨y.val,trivial⟩)

theorem sample_injective : Function.Injective (W.sample R) := by
  intro a b hab
  change (show C.sections R ⊤ from a) = (show C.sections R ⊤ from b)
  apply Subtype.ext
  funext y
  obtain ⟨i,hi⟩ := W.cover y.val
  let z : W.compact i := ⟨y.val,interior_subset hi⟩
  exact (W.recover R i a z).symm.trans (by rw [hab]; exact W.recover R i b z)

def closedSample : C.closedForms →ₗ[ℂ] W.WindowSpace (ℂ × ℂ) :=
  (W.sample oneLaw).comp C.closedForms.subtype

def oneSpace : C.closedForms ≃ₗ[ℂ] LinearMap.range W.closedSample :=
  LinearEquiv.ofInjective W.closedSample
    ((W.sample_injective oneLaw).comp Subtype.val_injective)

def twoSpace : lineGlobal (C.smooth twoLaw) ≃ₗ[ℂ] LinearMap.range (W.sample twoLaw) :=
  LinearEquiv.ofInjective (W.sample twoLaw) (W.sample_injective twoLaw)

end Windows

end LineCover

end QHD.StacksBridge.Analytification
