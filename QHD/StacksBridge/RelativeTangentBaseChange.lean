import QHD.StacksBridge.RelativeTangent
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.Topology.Sheaves.Modules.Recovery17.PullbackInternalHomCanonical

/-! # The canonical fibre tangent comparison

Use the actual dual as a `SheafHom` model for Stacks 0C6I. The map is
constructed for every cartesian square, but is proved invertible only
for flat pullback. In particular we do NOT assert that the comparison
on the special fibre is an isomorphism to its entire tangent sheaf.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.SheafHomPullback
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

variable {X X' S S' : Scheme.{u}}

/-- The actual dual carries the sectionwise characterization required
by the library's canonical internal-Hom pullback theorem. -/
def dualModel (F : X.Modules) : SheafHom X.sheaf F (structureModule X) where
  obj := dualSheaf F
  sectionsEquiv U := {
    toFun := fun s => ⟨s⟩
    invFun := fun s => s.val
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl }
  restrict_natural := by intros; rfl
  smul_natural := by intros; rfl

/-- Transport the characterization, not the underlying sheaf, along
isomorphisms of its two arguments. This lets the target of 0C6I be
literally the dual of the differentials of the base-changed scheme. -/
def dualModelOfIso {F F' G' : X.Modules} (a : F' ≅ F)
    (b : G' ≅ structureModule X) : SheafHom X.sheaf F' G' where
  obj := dualSheaf F
  sectionsEquiv U := by
    let aU := (_root_.SheafOfModules.overFunctor X.ringCatSheaf U).mapIso a
    let bU := (_root_.SheafOfModules.overFunctor X.ringCatSheaf U).mapIso b
    exact ((dualModel F).sectionsEquiv U).trans {
      toFun := fun m => aU.hom ≫ m ≫ bU.inv
      invFun := fun m => aU.inv ≫ m ≫ bU.hom
      left_inv := by intro m; simp [Category.assoc]
      right_inv := by intro m; simp [Category.assoc]
      map_add' := by intro m n; simp [Preadditive.comp_add, Preadditive.add_comp] }
  restrict_natural := by
    intro U V hVU s W hWV x
    change b.inv.val.app (op W)
        (((dualModel F).sectionsEquiv U s).val.app
          (op (Over.mk (homOfLE (hWV.trans hVU)))) (a.hom.val.app (op W) x)) =
      b.inv.val.app (op W)
        (((dualModel F).sectionsEquiv V ((dualSheaf F).val.map (homOfLE hVU).op s)).val.app
          (op (Over.mk (homOfLE hWV))) (a.hom.val.app (op W) x))
    exact congrArg (fun z => b.inv.val.app (op W) z)
      ((dualModel F).restrict_natural hVU s hWV (a.hom.val.app (op W) x))
  smul_natural := by
    intro U r s W hWU x
    change b.inv.val.app (op W)
        (((dualModel F).sectionsEquiv U (r • s)).val.app
          (op (Over.mk (homOfLE hWU))) (a.hom.val.app (op W) x)) =
      ((structureSheaf X.sheaf).obj.map (homOfLE hWU).op r) •
        b.inv.val.app (op W)
          (((dualModel F).sectionsEquiv U s).val.app
            (op (Over.mk (homOfLE hWU))) (a.hom.val.app (op W) x))
    exact (congrArg (fun z => b.inv.val.app (op W) z)
      ((dualModel F).smul_natural U r s hWU (a.hom.val.app (op W) x))).trans
      (map_smul (b.inv.val.app (op W)).hom _ _)

/-- Relative differentials commute with every base change (01V0). -/
def relativeCotangentBaseChange (g' : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback g' p' p g) :
    (Scheme.Modules.pullback g').obj p.relativeDifferentials ≅ p'.relativeDifferentials := by
  letI := Scheme.Hom.isIso_relativeDifferentialsMap_of_isPullback g' p' p g h
  exact asIso (Scheme.Hom.relativeDifferentialsMap g' p p' g h.w)

/-- The model of Hom on the base-changed scheme, using cotangent base
change and pullback of the structure sheaf. -/
def fibreDualModel (g' : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback g' p' p g) :
    SheafHom X'.sheaf ((Scheme.Modules.pullback g').obj p.relativeDifferentials)
      ((Scheme.Modules.pullback g').obj (structureModule X)) :=
  dualModelOfIso (relativeCotangentBaseChange g' p' p g h)
    (RingedSpaceModuleAdjunction.modulePullbackObjUnitIso g'.toLRSHom.toShHom)

/-- Canonical reduction of relative vector fields on an arbitrary
fibre square, including the closed fibre. -/
def relativeTangentBaseChangeMap (g' : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback g' p' p g) :
    (Scheme.Modules.pullback g').obj (relativeTangentSheaf p) ⟶ relativeTangentSheaf p' :=
  pullbackSheafHomMap g'.toLRSHom.toShHom p.relativeDifferentials (structureModule X)
    (dualModel p.relativeDifferentials) (fibreDualModel g' p' p g h)

/-- The generic (flat) fibre has exactly the pullback of the relative
vector fields. This is 0C6I applied to the finitely presented cotangent
sheaf, with the canonical map above. -/
theorem relativeTangentBaseChange_isIso (g' : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback g' p' p g) [Flat g'] [LocallyOfFinitePresentation p] :
    IsIso (relativeTangentBaseChangeMap g' p' p g h) := by
  letI : p.relativeDifferentials.IsFinitePresentation :=
    Scheme.Hom.isFinitePresentation_relativeDifferentials p
  exact isIso_pullbackSheafHomMap g'.toLRSHom.toShHom p.relativeDifferentials
    (structureModule X) (dualModel p.relativeDifferentials) (fibreDualModel g' p' p g h)
    (fun x => Flat.stalkMap g' x)

def relativeTangentBaseChange (g' : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback g' p' p g) [Flat g] [LocallyOfFinitePresentation p] :
    (Scheme.Modules.pullback g').obj (relativeTangentSheaf p) ≅ relativeTangentSheaf p' := by
  letI : Flat g' := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  letI := relativeTangentBaseChange_isIso g' p' p g h
  exact asIso (relativeTangentBaseChangeMap g' p' p g h)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.dualModelOfIso
#print axioms QHD.StacksBridge.relativeTangentBaseChangeMap
#print axioms QHD.StacksBridge.relativeTangentBaseChange_isIso
