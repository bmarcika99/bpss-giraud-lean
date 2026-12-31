import QHD.StacksBridge.AnalyticCoefficientDescent

/-! # Frames for a comparison of arbitrary bundles

The auxiliary bundles in a dimension shift need not be bundles of
differential forms. Work with the module on the analytic space itself.
Its sections over a preimage carry both the holomorphic scalar action
and, by restriction of scalars, the action from the scheme.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules}
  {M : _root_.Modules (holoSpace V)} {U W : Y.Opens} {n : ℕ}

abbrev directBundle (M : _root_.Modules (holoSpace V)) : Y.Modules :=
  (_root_.pushforward f).obj M

abbrev bundleSections (M : _root_.Modules (holoSpace V)) (U : Y.Opens) :
    ModuleCat.{0} ↥(holoRing (holoOpen f U)) :=
  M.val.obj (op (holoOpen f U))

def bundleCut (M : _root_.Modules (holoSpace V)) (j : W ≤ U) :
    bundleSections f M U →ₛₗ[restrictHolo (holoIncl f j)] bundleSections f M W :=
  M.val.restrictₛₗ (homOfLE (holoIncl f j)).op

variable (φ : F ⟶ directBundle f M)

def bundleImage (U : Y.Opens) :
    Γ(F,U) →ₛₗ[holomorphicValue f U] bundleSections f M U where
  toFun s := φ.val.app (op U) s
  map_add' a b := (φ.val.app (op U)).hom.map_add a b
  map_smul' r a := (φ.val.app (op U)).hom.map_smul r a

theorem bundleCut_image (j : W ≤ U) (s : Γ(F,U)) :
    bundleCut f M j (bundleImage f φ U s) = bundleImage f φ W (regularRes F j s) :=
  (PresheafOfModules.naturality_apply φ.val (homOfLE j).op s).symm

def BundleFrames (n : ℕ) : Prop :=
  ∀ (U : Y.Opens) (s : Fin n → Γ(F,U)), IsRegularFrame F U s →
    Function.Bijective (frameMap ↥(holoRing (holoOpen f U))
      (fun i => bundleImage f φ U (s i)))

theorem bundleFrames_of_forms {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : FormLaw E} (ψ : F ⟶ directForms f R) (h : HasComparisonFrames f ψ n) :
    BundleFrames f (M := holoModuleSheaf V R) ψ n := by
  intro U s hs
  exact analyticFrame_bijective f ψ h s hs (le_refl (holoOpen f U))

theorem bundle_frame_injective (h : BundleFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s)
    (hf : Function.Injective (holomorphicValue f U)) : Function.Injective (φ.app U) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := (regularFrame_bijective F hs).2 a
  obtain ⟨d, rfl⟩ := (regularFrame_bijective F hs).2 b
  have he : bundleImage f φ U (frameMap Γ(Y,U) s c) =
      bundleImage f φ U (frameMap Γ(Y,U) s d) := hab
  rw [image_frameMap, image_frameMap] at he
  have hc := (h U s hs).1 he
  exact congrArg (frameMap Γ(Y,U) s) (funext fun i => hf (congrFun hc i))

theorem bundle_injective (hF :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : BundleFrames f φ n)
    (hf : ∀ U : Y.Opens, Function.Injective (holomorphicValue f U))
    (U : Y.Opens) : Function.Injective (φ.app U) := by
  intro a b hab
  apply TopCat.Presheaf.IsSheaf.section_ext F.isSheaf
  intro y hy
  obtain ⟨W, hyW, s, hs⟩ := exists_regularFrame F n hF y
  let Z := W ⊓ U
  have i : Z ≤ W := inf_le_left
  have j : Z ≤ U := inf_le_right
  refine ⟨Z, j, ⟨hyW, hy⟩, ?_⟩
  apply bundle_frame_injective f φ h _ (regularFrame_restrict F hs i) (hf Z)
  change φ.app Z (OpenCech.res F j a) = φ.app Z (OpenCech.res F j b)
  rw [OpenCech.app_res, OpenCech.app_res, hab]

end QHD.StacksBridge.Analytification
