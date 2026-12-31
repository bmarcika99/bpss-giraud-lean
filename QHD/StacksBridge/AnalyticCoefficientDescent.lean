import QHD.StacksBridge.AnalyticPoleControl
import QHD.StacksBridge.AnalyticSectionInjectivity
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # The scalar algebraization step in degree zero

The remaining scalar statement concerns functions with controlled poles
on affine opens of the complex scheme. Once such a function is regular,
the local lifts of a global form agree on all overlaps by injectivity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

section General

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directForms f R)
  {U W : Y.Opens} {D : Opens V} {n : ℕ}

/-- The scalar algebraization problem. The pole condition is imposed at
every point of Y, including the complement of the affine open. -/
def AlgebraizesPoles : Prop :=
  ∀ (U : Y.Opens), IsAffineOpen U → ∀ z : holoRing (holoOpen f U),
    HasAlgebraicPoles f U z → ∃ b : Γ(Y,U), holomorphicValue f U b = z

theorem affine_lift_of_poles
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : HasComparisonFrames f φ n) (hp : AlgebraizesPoles f)
    (hU : IsAffineOpen U) (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s)
    (a : Γ(directForms f R,⊤)) :
    ∃ b : Γ(F,U), φ.app U b = OpenCech.res (directForms f R) le_top a := by
  let z : formsOver R (⊤ : Opens V) := a
  obtain ⟨c, hc⟩ := exists_expansion f φ h z s hs
  choose r hr using fun i => hp U hU (c i)
    (expansion_has_algebraic_poles f φ hF h s hs hc i)
  refine ⟨frameMap Γ(Y,U) s r, ?_⟩
  let k := le_refl (holoOpen f U)
  have e := restrictedImage_frameMap f φ k s r
  have er : (fun i => analyticScalars f k (r i)) = c := funext hr
  rw [er] at e
  exact e.trans hc

end General

theorem lift_global_of_local {Y : Scheme.{0}} {F G : Y.Modules} (φ : F ⟶ G)
    (hi : ∀ U, Function.Injective (φ.app U)) (a : Γ(G,⊤))
    (h : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      ∃ b : Γ(F,U), φ.app U b = OpenCech.res G le_top a) :
    ∃ b : Γ(F,⊤), φ.app ⊤ b = a := by
  classical
  choose U hy b hb using h
  have hcov : (⊤ : Y.Opens) ≤ iSup U := fun y _ => Opens.mem_iSup.mpr ⟨y, hy y⟩
  let S : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) := ⟨F.presheaf, F.isSheaf⟩
  have he : TopCat.Presheaf.IsCompatible S.obj U b := by
    intro x y
    let W := U x ⊓ U y
    have i : W ≤ U x := inf_le_left
    have j : W ≤ U y := inf_le_right
    change OpenCech.res F i (b x) = OpenCech.res F j (b y)
    apply hi W
    rw [OpenCech.app_res, OpenCech.app_res, hb, hb, OpenCech.res_res, OpenCech.res_res]
  obtain ⟨t, ht, _⟩ := S.existsUnique_gluing' U ⊤
    (fun i => homOfLE (le_top : U i ≤ ⊤)) hcov b he
  refine ⟨t, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
  intro y _
  refine ⟨U y, le_top, hy y, ?_⟩
  have e : OpenCech.res F (le_top : U y ≤ ⊤) t = b y := ht y
  change OpenCech.res G (le_top : U y ≤ ⊤) (φ.app ⊤ t) =
    OpenCech.res G (le_top : U y ≤ ⊤) a
  rw [← OpenCech.app_res, e, hb]

section General

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directForms f R)
  {U W : Y.Opens} {D : Opens V} {n : ℕ}

theorem comparison_zero_of_poles (r : Y ⟶ complexSpec) (hr : OverComplex r f)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : HasComparisonFrames f φ n)
    (hf : ∀ W : Y.Opens, Function.Injective (holomorphicValue f W))
    (hp : AlgebraizesPoles f) : Function.Bijective (analyticCohomologyMap r f hr φ 0) := by
  have hi := injective_on_regular_sections f φ hF h hf
  have hs : Function.Surjective (φ.app ⊤) := by
    intro a
    apply lift_global_of_local φ hi a
    intro y
    obtain ⟨U, hU, hy, s, hframe⟩ := affine_regularFrame hF y
    exact ⟨U, hy, affine_lift_of_poles f φ hF h hp hU s hframe a⟩
  have b : Function.Bijective (analyticSectionMap r f hr φ) := ⟨hi ⊤, hs⟩
  exact (holoModuleAtZero V R).symm.bijective.comp
    (b.comp (OpenCech.atZero (RingHom.id ℂ) r F).bijective)

end General

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

/-- Both degree-zero bijections follow from the same scalar assertion.
The hypotheses on coordinates, ranks and point detection have all been
discharged for the two maps. -/
theorem forms_zero_of_algebraizesPoles
    (hp : letI := smoothSurfaceAtlas p eqd hd
          AlgebraizesPoles (holomorphicMap p eqd hd)) :
    Function.Bijective (covectorComparisonMap p eqd hd 0) ∧
    Function.Bijective (volumeComparisonMap p eqd hd 0) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  constructor
  · exact comparison_zero_of_poles (holomorphicMap p eqd hd) (R := covectorLaw)
      (cotangentMorphism (complexProjection p) (holomorphicMap p eqd hd)
        (holomorphicMap_over p eqd hd)) (complexProjection p) (holomorphicMap_over p eqd hd)
      (complex_cotangent_rank p eqd hd) (cotangent_comparison_frames p eqd hd)
      (holomorphicValue_injective p eqd hd) hp
  · exact comparison_zero_of_poles (holomorphicMap p eqd hd) (R := volumeLaw)
      (volumeMorphism (complexProjection p) (holomorphicMap p eqd hd)
        (holomorphicMap_over p eqd hd)) (complexProjection p) (holomorphicMap_over p eqd hd)
      (complex_volume_rank p eqd hd) (volume_comparison_frames p eqd hd)
      (holomorphicValue_injective p eqd hd) hp

end QHD.StacksBridge.Analytification
