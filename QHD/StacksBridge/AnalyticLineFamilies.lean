import QHD.StacksBridge.AnalyticLineCech

/-! # Continuity for families generated locally by holomorphic scalars

A finite sum of fixed smooth sections multiplied by jointly continuous
families of holomorphic coefficients remains of this form after the
Dolbeault differential. This avoids any estimate on derivatives of
the varying coefficients. A partition operator has the same property
locally, since a weight vanishes near the complement of its domain.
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

def scale (R : SmoothLaw E) (B : Opens V) (g : holoRing B) (a : C.sectionModule R B) :
    C.sectionModule R B := (show C.sections R B from g • (show C.sections R B from a))

inductive Generated (C : LineCover M) (R : SmoothLaw E) (B : Opens V) :
    (T → C.sectionModule R B) → Prop where
  | basic (g : T → ↥(holoRing B)) (a : C.sectionModule R B)
      (hg : Continuous (fun z : T × ↥B => (g z.1).val z.2)) :
      Generated C R B (fun t => C.scale R B (g t) a)
  | add {a b : T → C.sectionModule R B} (ha : Generated C R B a) (hb : Generated C R B b) :
      Generated C R B (fun t => a t + b t)

def LocalFamily (R : SmoothLaw E) (B : Opens V) (a : T → C.sectionModule R B) : Prop :=
  ∀ x ∈ B, ∃ (D : Opens V) (k : D ≤ B), x ∈ D ∧
    C.Generated R D (fun t => C.restrict R k (a t))

theorem generated_zero (R : SmoothLaw E) (B : Opens V) :
    C.Generated R B (fun _ : T => 0) := by
  have e : (fun _ : T => (0 : C.sectionModule R B)) =
      (fun _ => C.scale R B 0 0) := by
    funext _
    exact (zero_smul (↥(holoRing B)) (0 : C.sections R B)).symm
  rw [e]
  exact Generated.basic _ _ (continuous_const (y := (0 : ℂ)))

theorem generated_map (k : A ≤ B) (f : C.sectionModule R B →ₗ[ℂ] C.sectionModule S A)
    (hf : ∀ (c : holoRing B) (u : C.sectionModule R B), f (C.scale R B c u) =
      C.scale S A (restrictHolo k c) (f u)) {a : T → C.sectionModule R B}
    (h : C.Generated R B a) : C.Generated S A (fun t => f (a t)) := by
  induction h with
  | basic g u hg =>
    simp only [hf]
    refine Generated.basic (fun t => restrictHolo k (g t)) (f u) ?_
    let inc : ↥A → ↥B := fun y => ⟨y.val,k y.property⟩
    have hc : Continuous inc := continuous_subtype_val.subtype_mk _
    exact hg.comp (continuous_fst.prodMk (hc.comp continuous_snd))
  | add _ _ ih ih' =>
    simp only [map_add]
    exact Generated.add ih ih'

theorem generated_restrict {a : T → C.sectionModule R B} (h : C.Generated R B a) (k : A ≤ B) :
    C.Generated R A (fun t => C.restrict R k (a t)) :=
  C.generated_map k (C.restrict R k) (fun _ _ => rfl) h

theorem family_of_generated {a : T → C.sectionModule R B} (h : C.Generated R B a) :
    C.LocalFamily R B a :=
  fun _ hx => ⟨B,le_rfl,hx,C.generated_restrict h le_rfl⟩

theorem family_add {a b : T → C.sectionModule R B}
    (ha : C.LocalFamily R B a) (hb : C.LocalFamily R B b) :
    C.LocalFamily R B (fun t => a t + b t) := by
  intro x hx
  obtain ⟨D,k,hd,ed⟩ := ha x hx
  obtain ⟨G,l,hg,eg⟩ := hb x hx
  refine ⟨D ⊓ G,inf_le_left.trans k,⟨hd,hg⟩,?_⟩
  simp only [map_add]
  exact Generated.add (C.generated_restrict ed (inf_le_left : D ⊓ G ≤ D))
    (C.generated_restrict eg (inf_le_right : D ⊓ G ≤ G))

theorem family_derivative {d : SmoothOperator R S} (h : Compatible d)
    {a : T → C.sectionModule R B} (ha : C.LocalFamily R B a) :
    C.LocalFamily S B (fun t => C.derivative h B (a t)) := by
  intro x hx
  obtain ⟨D,k,hd,ed⟩ := ha x hx
  refine ⟨D,k,hd,?_⟩
  simp only [← C.derivative_res]
  exact C.generated_map le_rfl (C.derivative h D)
    (fun c u => (C.diff h D).map_smul c u) ed

variable (p : Weights U)

def multiplyWeight (R : SmoothLaw E) (B : Opens V) (i : ι) :
    C.sectionModule R B →ₗ[ℂ] C.sectionModule R B :=
  (C.cut p R i B).comp (C.restrict R (inf_le_right : U i ⊓ B ≤ B))

theorem weight_scale (i : ι) (c : holoRing B) (u : C.sectionModule R B) :
    C.multiplyWeight p R B i (C.scale R B c u) =
      C.scale R B c (C.multiplyWeight p R B i u) := by
  classical
  let v : C.sections R B := u
  change (show C.sections R B from C.multiplyWeight p R B i (C.scale R B c u)) =
    c • (show C.sections R B from C.multiplyWeight p R B i u)
  apply Subtype.ext
  funext y
  change cutValue (U i) B (p.w i) (fun z =>
    c.val ⟨z.val,z.property.2⟩ • v.val ⟨z.val,z.property.2⟩) y =
      c.val y • cutValue (U i) B (p.w i) (fun z => v.val ⟨z.val,z.property.2⟩) y
  by_cases e : y.val ∈ U i
  · simp only [cutValue,dif_pos e]
    exact smul_comm _ _ _
  · simp only [cutValue,dif_neg e,smul_zero]

theorem family_cut (i : ι) {a : T → C.sectionModule R (U i ⊓ B)}
    (ha : C.LocalFamily R (U i ⊓ B) a) :
    C.LocalFamily R B (fun t => C.cut p R i B (a t)) := by
  classical
  intro x hx
  by_cases h : x ∈ U i
  · obtain ⟨D,k,hd,ed⟩ := ha x ⟨h,hx⟩
    let l : D ≤ B := k.trans inf_le_right
    refine ⟨D,l,hd,?_⟩
    have e : (fun t => C.restrict R l (C.cut p R i B (a t))) =
        (fun t => C.multiplyWeight p R D i (C.restrict R k (a t))) := by
      funext t
      apply Subtype.ext
      funext y
      let v : C.sections R (U i ⊓ B) := a t
      change cutValue (U i) B (p.w i) v.val ⟨y.val,l y.property⟩ =
        cutValue (U i) D (p.w i) (fun z => v.val ⟨z.val,k z.property.2⟩) y
      simp only [cutValue,dif_pos (k y.property).1]
    rw [e]
    exact C.generated_map le_rfl (C.multiplyWeight p R D i) (C.weight_scale p i) ed
  · let G : Opens V := ⟨(tsupport (p.w i))ᶜ,isClosed_closure.isOpen_compl⟩
    let D := B ⊓ G
    have k : D ≤ B := inf_le_left
    refine ⟨D,k,⟨hx,fun hm => h (p.small i hm)⟩,?_⟩
    have e : (fun t => C.restrict R k (C.cut p R i B (a t))) =
        (fun _ : T => (0 : C.sectionModule R D)) := by
      funext t
      apply Subtype.ext
      funext y
      let v : C.sections R (U i ⊓ B) := a t
      have hw : p.w i y.val = 0 := image_eq_zero_of_notMem_tsupport y.property.2
      change cutValue (U i) B (p.w i) v.val ⟨y.val,k y.property⟩ = 0
      by_cases hy : y.val ∈ U i
      · simp only [cutValue,dif_pos hy,hw,Complex.ofReal_zero,zero_smul]
      · exact dif_neg hy
    rw [e]
    exact C.generated_zero R D

theorem family_mix (a : T → ∀ i, C.sectionModule R (U i ⊓ B))
    (ha : ∀ i, C.LocalFamily R (U i ⊓ B) (fun t => a t i)) :
    C.LocalFamily R B (fun t => C.mix p R B (a t)) := by
  classical
  simp only [C.mix_apply]
  suffices ∀ s : Finset ι, C.LocalFamily R B (fun t => ∑ i ∈ s, C.cut p R i B (a t i)) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact C.family_of_generated (C.generated_zero R B)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact C.family_add (C.family_cut p i (ha i)) ih

end LineCover

end QHD.StacksBridge.Analytification
