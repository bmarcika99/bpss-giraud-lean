import QHD.StacksBridge.AnalyticLineFamilies
import QHD.StacksBridge.AnalyticLineCorrection

/-! # Norm continuity of the sections produced from a family

Check joint continuity of the coefficients in one fixed frame, then
use compactness of the sets on which the uniform norm is computed.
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

def view (R : SmoothLaw E) (i : V) (x : V) (hx : x ∈ B) (hi : x ∈ C.dom i)
    (a : C.sectionModule R B) : E :=
  R.pull (chartJac i x x) ((C.readLine (R := R) (B := B) i a).val ⟨x,hx,hi⟩)

theorem view_scale {x i : V} (hx : x ∈ B) (hi : x ∈ C.dom i)
    (g : holoRing B) (a : C.sectionModule R B) :
    C.view R i x hx hi (C.scale R B g a) = g.val ⟨x,hx⟩ • C.view R i x hx hi a := by
  let c := (C.changeOfFrame i x).val ⟨x,C.mem x,hi⟩
  let u := (show C.sections R B from a).val ⟨x,hx⟩
  change R.pull _ (c • (g.val ⟨x,hx⟩ • u)) = g.val ⟨x,hx⟩ • R.pull _ (c • u)
  rw [smul_comm c,map_smul]

theorem view_add {x i : V} (hx : x ∈ B) (hi : x ∈ C.dom i)
    (a b : C.sectionModule R B) :
    C.view R i x hx hi (a+b) = C.view R i x hx hi a + C.view R i x hx hi b := by
  let c := (C.changeOfFrame i x).val ⟨x,C.mem x,hi⟩
  let u := (show C.sections R B from a).val ⟨x,hx⟩
  let v := (show C.sections R B from b).val ⟨x,hx⟩
  change R.pull _ (c • (u+v)) = R.pull _ (c • u) + R.pull _ (c • v)
  rw [smul_add,map_add]

variable {Z : Type} [TopologicalSpace Z] {i : V}

theorem continuous_view (y : Z → V) (hy : Continuous y) (hB : ∀ z, y z ∈ B)
    (hD : ∀ z, y z ∈ C.dom i) (hI : ∀ z, y z ∈ (surfaceChart i).source) (a : C.sectionModule R B) :
    Continuous (fun z => C.view R i (y z) (hB z) (hD z) a) := by
  let b := C.readLine (R := R) (B := B) i a
  have e : (fun z => C.view R i (y z) (hB z) (hD z) a) =
      fun z => readSmooth R b.val i (surfaceChart i (y z)) :=
    funext fun z => (readSmooth_at R b.val (hI z) ⟨hB z,hD z⟩).symm
  rw [e]
  apply continuous_iff_continuousAt.mpr
  intro z
  have hchart : ContinuousAt (fun v : V => surfaceChart i v) (y z) :=
    (surfaceChart i).continuousOn.continuousAt
      ((surfaceChart i).open_source.mem_nhds (hI z))
  have hread : ContinuousAt (readSmooth R b.val i) (surfaceChart i (y z)) :=
    (b.property i (y z) ⟨hB z,hD z⟩ (hI z)).continuousAt
  have hlocal : ContinuousAt (fun v : V => readSmooth R b.val i (surfaceChart i v)) (y z) :=
    hread.comp hchart
  exact hlocal.comp (hy.continuousAt : ContinuousAt y z)

theorem generated_continuous (y : Z → V) (hy : Continuous y) (hB : ∀ z, y z ∈ B)
    (hD : ∀ z, y z ∈ C.dom i) (hI : ∀ z, y z ∈ (surfaceChart i).source)
    (q : Z → T) (hq : Continuous q) {a : T → C.sectionModule R B} (h : C.Generated R B a) :
    Continuous (fun z => C.view R i (y z) (hB z) (hD z) (a (q z))) := by
  induction h with
  | basic g u hg =>
    simp only [C.view_scale]
    exact (hg.comp (hq.prodMk (hy.subtype_mk hB))).smul (C.continuous_view y hy hB hD hI u)
  | add _ _ h₁ h₂ =>
    simp only [C.view_add]
    exact h₁.add h₂

theorem family_continuous (y : Z → V) (hy : Continuous y) (hB : ∀ z, y z ∈ B)
    (hD : ∀ z, y z ∈ C.dom i) (hI : ∀ z, y z ∈ (surfaceChart i).source)
    (q : Z → T) (hq : Continuous q) {a : T → C.sectionModule R B} (h : C.LocalFamily R B a) :
    Continuous (fun z => C.view R i (y z) (hB z) (hD z) (a (q z))) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨D,k,hd,ed⟩ := h (y z) (hB z)
  have hc : ContinuousOn (fun u => C.view R i (y u) (hB u) (hD u) (a (q u)))
      (y ⁻¹' (D : Set V)) := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact C.generated_continuous (fun u : ↥(y ⁻¹' (D : Set V)) => y u.val)
      (hy.comp continuous_subtype_val) (fun u => u.property)
      (fun u => hD u.val) (fun u => hI u.val)
      (fun u => q u.val) (hq.comp continuous_subtype_val) ed
  exact hc.continuousAt ((D.isOpen.preimage hy).mem_nhds hd)

theorem family_restrict (k : A ≤ B) {a : T → C.sectionModule R B} (h : C.LocalFamily R B a) :
    C.LocalFamily R A (fun t => C.restrict R k (a t)) := by
  intro x hx
  obtain ⟨D,l,hD,e⟩ := h x (k hx)
  exact ⟨A ⊓ D,inf_le_left,⟨hx,hD⟩,C.generated_restrict e (inf_le_right : A ⊓ D ≤ D)⟩

theorem family_insert (p : Weights U) {a : T → C.single R U}
    (h : ∀ i, C.LocalFamily R (U i) (fun t => a t i)) :
    C.LocalFamily R ⊤ (fun t => C.insert p R (a t)) :=
  C.family_mix p (B := ⊤) (fun t i =>
    C.restrict R (inf_le_left : U i ⊓ ⊤ ≤ U i) (a t i))
    (fun i => C.family_restrict inf_le_left (h i))

theorem insert_restrictions (p : Weights U) {a : C.single R U} (b : C.sectionModule R ⊤)
    (e : ∀ i, a i = C.restrict R (le_top : U i ≤ ⊤) b) :
    C.insert p R a = b := by
  change C.mix p R ⊤ (fun i => C.restrict R (inf_le_left : U i ⊓ ⊤ ≤ U i) (a i)) = b
  simp only [e,C.restrict_restrict]
  exact C.mix_res_self p b

namespace Windows

variable {C} (W : C.Windows) [CompactSpace V]

attribute [local instance] compactSpace_piece

theorem family_sample {a : T → C.sectionModule R ⊤} (h : C.LocalFamily R ⊤ a) :
    Continuous (fun t => W.sample R (a t)) := by
  apply continuous_pi
  intro j
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc := C.family_continuous (fun z : T × ↥(W.compact j) => z.2.val)
    (continuous_subtype_val.comp continuous_snd) (fun _ => trivial)
    (fun z => (W.inside j z.2.property).1) (fun z => (W.inside j z.2.property).2)
    Prod.fst continuous_fst h
  have e : (fun z : T × ↥(W.compact j) => W.onWindow R j (a z.1) z.2) =
      fun z => C.view R j.val z.2.val (B := ⊤) trivial (W.inside j z.2.property).1 (a z.1) :=
    funext fun z => W.onWindow_eq R j (a z.1) z.2
  change Continuous (fun z : T × ↥(W.compact j) => W.onWindow R j (a z.1) z.2)
  rw [e]
  exact hc

end Windows

end LineCover

end QHD.StacksBridge.Analytification
