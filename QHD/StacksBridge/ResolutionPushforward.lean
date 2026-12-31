import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import QHD.StacksBridge.ResolutionPushforwardCore
import StacksFrontier.AlgebraicGeometry.FormalFunctions.StalkHigherDirectImage

/-! # Structure-sheaf pushforward and higher-direct-image stalks for resolutions

This module exposes two Stacks results in the QHD project vocabulary. The
structure-sheaf proof is isolated in `ResolutionPushforwardCore`, so importing
it does not pull in the unrelated connected-fibre theorem.
For a proper birational morphism onto a normal integral scheme, the structure
sheaf pushes forward to the structure sheaf.  For a quasi-compact and
quasi-separated morphism, the stalk of every higher direct image is the
cohomology of the base change to the local spectrum.

The second result is the local bridge needed to compare the global Leray
terms with the local resolution cohomology used in the QHD argument.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u
universe r u₁ v₁ u₂ v₂

namespace QHD.StacksBridge

/-- An isomorphism of the underlying structure-sheaf morphism induces an
isomorphism of the associated sheaf-of-rings morphism. -/
private theorem isIso_toRingCatSheafHom_of_isIso_c
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hc : IsIso f.c) :
    IsIso f.toRingCatSheafHom := by
  have hval : IsIso ((sheafToPresheaf _ RingCat.{u}).map f.toRingCatSheafHom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro U
    have : IsIso (f.c.app U) := NatIso.isIso_app_of_isIso _ U
    exact inferInstanceAs (IsIso ((forget₂ CommRingCat RingCat.{u}).map (f.c.app U)))
  exact (fullyFaithfulSheafToPresheaf _ RingCat.{u}).isIso_of_isIso_map _

/-- If a morphism of sheaves of rings is an isomorphism, then the associated
canonical morphism of sheaves of modules is an isomorphism.  This is the
small generic bridge used in StacksFrontier's blowup structure-sheaf result;
we keep its proof here to avoid importing that result's unrelated blowup
machinery. -/
private theorem isIso_unitToPushforwardObjUnit_of_isIso
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {Fun : C ⥤ D}
    {S : Sheaf J RingCat.{r}} {Rg : Sheaf K RingCat.{r}}
    [Functor.IsContinuous Fun J K]
    (φ : S ⟶ (Fun.sheafPushforwardContinuous RingCat.{r} J K).obj Rg)
    [IsIso φ] : IsIso (_root_.SheafOfModules.unitToPushforwardObjUnit φ) := by
  rw [← isIso_iff_of_reflects_iso _ (_root_.SheafOfModules.forget.{r} S ⋙
    PresheafOfModules.toPresheaf S.obj), NatTrans.isIso_iff_isIso_app]
  intro X
  have h0 : IsIso ((sheafToPresheaf J RingCat.{r}).map φ) := inferInstance
  have h1 : IsIso (φ.hom.app X) := NatIso.isIso_app_of_isIso φ.hom X
  rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{r}), isIso_iff_bijective]
  have h2 : (forget AddCommGrpCat.{r}).map (((_root_.SheafOfModules.forget.{r} S ⋙
      PresheafOfModules.toPresheaf S.obj).map
      (_root_.SheafOfModules.unitToPushforwardObjUnit φ)).app X) =
      (forget RingCat.{r}).map (φ.hom.app X) := by
    ext x
    exact _root_.SheafOfModules.unitToPushforwardObjUnit_val_app_apply φ x
  rw [h2]
  exact ConcreteCategory.bijective_of_isIso (φ.hom.app X)

/-- The scheme-specialized wrapper makes the category of `Y`-modules explicit. -/
private theorem isIso_unitToPushforwardObjUnit_of_isIso_c
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hc : IsIso f.c) :
    IsIso (C := Y.Modules)
      (_root_.SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  have : IsIso (C := CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
      f.toRingCatSheafHom := isIso_toRingCatSheafHom_of_isIso_c f hc
  exact isIso_unitToPushforwardObjUnit_of_isIso f.toRingCatSheafHom

/-- A proper birational morphism onto a normal integral scheme has the
canonical structure-sheaf map invertible.  This is Stacks Tag 0AY8, using the structure-sheaf part
of the proof in the pinned Stacks dependency, isolated in a QHD module. -/
theorem resolution_structureSheaf_pushforward_isIso
    {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y] [IsNormal Y]
    (rho : Z ⟶ Y) [IsProper rho] (hbir : IsBirational rho) :
    IsIso rho.c := by
  -- The generic-fibre argument is the proof of Stacks Tag 0AY8 used in
  -- CompletionVanishingDescends, without importing that or the blowup theory.
  letI : IsIso (rho.fiberToSpecResidueField (genericPoint Y)) :=
    AlgebraicGeometry.qhd_isIso_fiberToSpecResidueField_genericPoint_of_isBirational rho hbir
  letI : IsIso (rho.fiberToSpecResidueField (genericPoint Y)).appTop := by
    have hc : IsIso (rho.fiberToSpecResidueField (genericPoint Y)).c :=
      PresheafedSpace.c_isIso_of_iso
        (rho.fiberToSpecResidueField (genericPoint Y)).toPshHom
    exact NatIso.isIso_app_of_isIso _ (Opposite.op ⊤)
  have hΓ : IsIso ((Scheme.ΓSpecIso (Y.residueField (genericPoint Y))).inv ≫
      (rho.fiberToSpecResidueField (genericPoint Y)).appTop) := inferInstance
  have hgen : ∀ x : Z, x ∈ genericPoints Z → rho x = genericPoint Y := by
    intro x hx
    have hmem := hbir.bijOn.mapsTo hx
    rwa [genericPoints_eq_singleton, Set.mem_singleton_iff] at hmem
  exact Stacks.SteinFactorization.qhd_isIso_c_of_isNormal rho hgen hΓ

/-- The same pushforward identification, now as an isomorphism of
`O_Y`-modules. -/
theorem resolution_unit_pushforward_isIso
    {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y] [IsNormal Y]
    (rho : Z ⟶ Y) [IsProper rho] (hbir : IsBirational rho) :
    IsIso (C := Y.Modules)
      (_root_.SheafOfModules.unitToPushforwardObjUnit rho.toRingCatSheafHom) := by
  exact isIso_unitToPushforwardObjUnit_of_isIso_c rho
    (resolution_structureSheaf_pushforward_isIso rho hbir)

/-- The canonical module-sheaf isomorphism `O_Y ≅ rho_* O_Z` for a proper
birational morphism onto a normal integral target. -/
noncomputable def resolution_structureSheaf_pushforward_iso
    {Z Y : Scheme.{u}} [IsIntegral Z] [IsIntegral Y] [IsNormal Y]
    (rho : Z ⟶ Y) [IsProper rho] (hbir : IsBirational rho) :
    @Iso Y.Modules _ (_root_.SheafOfModules.unit Y.ringCatSheaf)
      ((Scheme.Modules.pushforward rho).obj (_root_.SheafOfModules.unit Z.ringCatSheaf)) :=
  @asIso Y.Modules _ _ _
    (_root_.SheafOfModules.unitToPushforwardObjUnit rho.toRingCatSheafHom)
    (resolution_unit_pushforward_isIso rho hbir)

/-- The stalk of `R^p rho_* F` at a point is the cohomology of the pullback
of `F` to the base change over the local ring at that point.  This is Stacks
Tag 02OD, in the module form provided by `StalkHigherDirectImage`. -/
theorem resolution_higherDirectImage_stalk
    {Z Y : Scheme.{u}} (rho : Z ⟶ Y)
    [QuasiCompact rho] [QuasiSeparated rho]
    (F : Z.Modules) [F.IsQuasicoherent] (y : Y) (p : ℕ) :
    Nonempty
      (Stacks.FormalFunctions.higherDirectImageStalk rho F y p ≃ₗ[Y.presheaf.stalk y]
        Stacks.Cohomology.FormalFunctions.cohomologyOverBase
          (Y.presheaf.stalk y)
          (Stacks.FormalFunctions.stalkBaseChangeStructure rho y) p
          (Stacks.FormalFunctions.stalkBaseChangeModule rho F y)) :=
  Stacks.FormalFunctions.nonempty_higherDirectImageStalkLinearEquiv rho F y p

end QHD.StacksBridge

#print axioms QHD.StacksBridge.resolution_structureSheaf_pushforward_isIso
#print axioms QHD.StacksBridge.resolution_unit_pushforward_isIso
#print axioms QHD.StacksBridge.resolution_structureSheaf_pushforward_iso
#print axioms QHD.StacksBridge.resolution_higherDirectImage_stalk

end
