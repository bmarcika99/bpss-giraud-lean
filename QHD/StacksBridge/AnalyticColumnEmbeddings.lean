import QHD.StacksBridge.AnalyticPullbackExact

/-! # Two comparison sequences for each of the three columns

Each quotient is a bundle, and the next exponent can be chosen after
the quotient is known. The upper modules in both middle terms are
finite summands of the actual pullbacks of the chosen powers.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
open Stacks.Ample

section General

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) {M Z : Y.Modules} {n t : ℕ}

private abbrev directMap {A B : _root_.Modules (holoSpace V)} (g : A ⟶ B) :
    directBundle f A ⟶ directBundle f B :=
  (_root_.pushforward f).map g

private theorem directMap_comp {A B C : _root_.Modules (holoSpace V)}
    (u : A ⟶ B) (v : B ⟶ C) :
    directMap f (u ≫ v) = directMap f u ≫ directMap f v := by
  change (_root_.pushforward f).map (u ≫ v) =
    (_root_.pushforward f).map u ≫ (_root_.pushforward f).map v
  exact (_root_.pushforward f).map_comp u v

theorem finiteSummand_pull {T : Y.Modules} (h : FiniteSummand T M) :
    FiniteSummand (pullModule f T) (pullModule f M) := by
  let L : _root_.Modules Y.toRingedSpace ⥤ _root_.Modules (holoSpace V) := _root_.pullback f
  letI : L.Additive := pullback_additive f
  have h' : @FiniteSummand (_root_.Modules Y.toRingedSpace)
      (inferInstance : Category (_root_.Modules Y.toRingedSpace))
      (inferInstance : Preadditive (_root_.Modules Y.toRingedSpace)) T M := h
  obtain ⟨k,p,i,e⟩ := h'
  refine ⟨k,fun j => L.map (p j),fun j => L.map (i j),?_⟩
  have he := congrArg (fun u : M ⟶ M => L.map u) e
  rw [L.map_sum, L.map_id] at he
  simpa only [Functor.map_comp] using he

theorem realized_extension {X : ComparisonPair f} (hx : Realized f X)
    {i : X.lower ⟶ M} {p : M ⟶ Z} {w : i ≫ p = 0}
    (h : (ShortComplex.mk i p w).ShortExact) (hf : BundleRank (Y := Y) X.lower n)
    (hz : BundleRank Z t) :
    Nonempty (ComparisonPair.Extension X (pullPair f M) (pullPair f Z)) := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨w',h'⟩ := pullback_bundle_shortExact f (i := i) (p := p) h hf hz
  let L := _root_.pullback f
  let j := e.inv ≫ L.map i
  have wj : j ≫ L.map p = 0 := by
    change (e.inv ≫ L.map i) ≫ L.map p = 0
    rw [Category.assoc, w', comp_zero]
  let a : ShortComplex.mk j (L.map p) wj ≅ ShortComplex.mk (L.map i) (L.map p) w' :=
    ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _) (by simp [j]) (by simp)
  have heR : X.arrow = pullUnit f X.lower ≫ directMap f e.hom := by
    simpa [directMap, directBundle] using he
  have left : i ≫ pullUnit f M = X.arrow ≫ directMap f j := by
    have nat : i ≫ pullUnit f M = pullUnit f X.lower ≫ directMap f (L.map i) :=
      (_root_.pullbackPushforwardAdjunction f).unit.naturality i
    have hj : e.hom ≫ j = L.map i := by
      dsimp [j]
      rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
    rw [nat, ← hj, directMap_comp f e.hom j, ← Category.assoc, ← heR]
    rfl
  exact ⟨{ i := i
           p := p
           j := j
           r := L.map p
           ip := w
           jr := wj
           lower_exact := h
           upper_exact := ShortComplex.shortExact_of_iso a.symm h'
           left := left
           right := (_root_.pullbackPushforwardAdjunction f).unit.naturality p }⟩

def analyticPowers (L : Y.Modules) [IsInvertibleModule Y L] (d : ℕ) :
    _root_.Modules (holoSpace V) :=
  pullModule f (tensorPowModule Y L (d : ℤ))

variable (r : Y ⟶ complexSpec) [IsProper r]
  (L : Y.Modules) [IsInvertibleModule Y L] (hL : Stacks.Ample.IsAmple Y L)

include r hL in
theorem high_embedding_of_realized {X : ComparisonPair f}
    (hx : Realized f X) (hf : BundleRank (Y := Y) X.lower n)
    {further : ComparisonPair f → Prop}
    (nextStep : ∀ (T : Y.Modules) (k : ℕ), BundleRank T k → further (pullPair f T)) :
    HighEmbedding f L (analyticPowers f L) X further := by
  intro N
  obtain ⟨d,hd,M,Z,i,p,w,hs,⟨m,hm⟩,⟨t,hz⟩,hsum⟩ :=
    high_bundle_sequences r L hL X.lower n hf N
  exact ⟨d,hd,pullPair f M,pullPair f Z,realized_extension f hx hs hf hz,
    pullPair_framed f hm,pullPair_framed f hz,hsum,finiteSummand_pull f hsum,nextStep Z t hz⟩

include r hL in
theorem two_embeddings_of_realized {X : ComparisonPair f}
    (hx : Realized f X) (hf : BundleRank (Y := Y) X.lower n) :
    TwoEmbeddings f L (analyticPowers f L) X := by
  unfold TwoEmbeddings
  apply high_embedding_of_realized f r L hL hx hf
  intro T k ht
  exact high_embedding_of_realized f r L hL (pullPair_realized f T) ht (fun _ _ _ => trivial)

include r hL in
theorem two_embeddings_of_frames {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : FormLaw E} {F : Y.Modules} (φ : F ⟶ directForms f R)
    (hf : BundleRank F n) (h : HasComparisonFrames f φ n) :
    TwoEmbeddings f L (analyticPowers f L) (formPair f φ) :=
  two_embeddings_of_realized f r L hL (formPair_realized f φ hf h) hf

end General

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (L : (complexScheme p).Modules) [IsInvertibleModule (complexScheme p) L]

theorem column_embeddings (hp : IsProjectiveMorphism p)
    (hL : Stacks.Ample.IsAmple (complexScheme p) L) :
    letI := smoothSurfaceAtlas p eqd hd
    ColumnEmbeddings p eqd hd L (analyticPowers (holomorphicMap p eqd hd) L) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  letI : IsProper (complexProjection p) :=
    isProper_of_isProjectiveMorphism _ (complex_projection_projective p hp)
  let f := holomorphicMap p eqd hd
  let r := complexProjection p
  let e := holomorphicMap_over p eqd hd
  unfold ColumnEmbeddings
  exact ⟨two_embeddings_of_frames f r L hL (R := functionLaw) (functionMorphism f)
      (SurfaceRR.line_rank (SurfaceRR.unit_line (complexScheme p))) (function_comparison_frames f),
    two_embeddings_of_frames f r L hL (R := covectorLaw) (cotangentMorphism r f e)
      (complex_cotangent_rank p eqd hd) (cotangent_comparison_frames p eqd hd),
    two_embeddings_of_frames f r L hL (R := volumeLaw) (volumeMorphism r f e)
      (complex_volume_rank p eqd hd) (volume_comparison_frames p eqd hd)⟩

variable [ConnectedSpace (complexManifoldSpace p)]

theorem positive_comparisons_of_power_vanishing (hp : IsProjectiveMorphism p)
    (hL : Stacks.Ample.IsAmple (complexScheme p) L)
    (hv : letI := smoothSurfaceAtlas p eqd hd
          AnalyticPowerVanishing (V := complexManifoldSpace p)
            (analyticPowers (holomorphicMap p eqd hd) L)) :
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) :=
  positive_comparisons_of_high_embeddings p eqd hd hp hL hv
    (column_embeddings p eqd hd L hp hL)

end QHD.StacksBridge.Analytification
