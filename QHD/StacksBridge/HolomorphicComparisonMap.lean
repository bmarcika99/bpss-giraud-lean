import QHD.StacksBridge.RingedCohomologyMap
import QHD.StacksBridge.GiraudFormsComparison

/-! # Maps into cohomology over the holomorphic structure sheaf

A morphism from the holomorphic ringed space to a complex scheme gives a
map on functions. For any column the map in degree zero is defined on
sections and the positive degrees use the derived cohomology map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open Stacks.Cohomology.FormalFunctions (baseRingHom)
open scoped Stacks.StandardDerivedModel

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

abbrev holoSpace (V : TopCat.{0}) [ChartedSpace CPlane V] : RingedSpace.{0,0} where
  carrier := V
  presheaf := holoStructurePresheaf V
  IsSheaf := holoStructure_isSheaf V

variable {X : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (p : X ⟶ Spec (.of ℂ)) (f : holoSpace V ⟶ X.toRingedSpace)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev holoOpen (U : X.Opens) : Opens V := (Opens.map f.hom.base).obj U

abbrev directForms (R : FormLaw E) : X.Modules :=
  (_root_.pushforward f).obj (holoModuleSheaf V R)

abbrev holomorphicValue (U : X.Opens) : Γ(X,U) →+* holoRing (holoOpen f U) :=
  (f.hom.c.app (op U)).hom

theorem holomorphicValue_res {U W : X.Opens} (i : W ≤ U) (s : Γ(X,U)) :
    holomorphicValue f W (X.presheaf.map (homOfLE i).op s) =
      restrictHolo (show holoOpen f W ≤ holoOpen f U from fun _ h => i h)
        (holomorphicValue f U s) :=
  ConcreteCategory.congr_hom (f.hom.c.naturality (homOfLE i).op) s

def functionMorphism : structureModule X ⟶ directForms f functionLaw where
  val :=
    { app U := by
        -- Construct the morphism with its bundled source and target. In
        -- particular, keep the direct image's own restricted scalar action.
        change ModuleCat.Hom ((structureModule X).val.obj U)
          ((directForms f functionLaw).val.obj U)
        refine (ModuleCat.homEquiv
          (M := (structureModule X).val.obj U)
          (N := (directForms f functionLaw).val.obj U)).symm
          { toFun := fun s => holomorphicValue f U.unop s
            map_add' := ?_
            map_smul' := ?_ }
        · intro a b
          exact map_add (holomorphicValue f U.unop) a b
        · intro a b
          exact map_mul (holomorphicValue f U.unop) a b
      naturality := by
        intro U W i
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        exact holomorphicValue_res f i.unop.le }

def OverComplex : Prop :=
  ∀ z : ℂ, holomorphicValue f ⊤ (baseRingHom ℂ p z) = holoScalars V z

theorem scalar_square (h : OverComplex p f) :
    holoScalars V = (Stacks.Cohomology.globalSectionsRingHom f).hom.comp (baseRingHom ℂ p) :=
  RingHom.ext fun z => (h z).symm

variable (h : OverComplex p f) {F : X.Modules} {R : FormLaw E}

def analyticSectionMap (φ : F ⟶ directForms f R) :
    OpenCech.globalSpace (RingHom.id ℂ) p F →ₗ[ℂ] formModule R (⊤ : Opens V) where
  toFun := fun s => φ.val.app (op ⊤) s
  map_add' := fun a b => map_add (φ.val.app (op ⊤)).hom a b
  map_smul' z a := by
    refine ((φ.val.app (op ⊤)).hom.map_smul (baseRingHom ℂ p z) a).trans ?_
    exact congrArg (fun c : holoRing (⊤ : Opens V) =>
      c • (show formsOver R (⊤ : Opens V) from φ.val.app (op ⊤) a)) (h z)

def holoModuleAtZero (V : TopCat.{0}) [ChartedSpace CPlane V] (R : FormLaw E) :
    holoModuleH V R 0 ≃ₗ[ℂ] formModule R (⊤ : Opens V) :=
  sectionsH_zero (holoStructure V) (holoScalars V) (holoModuleSheaf V R)

def analyticCohomologyMap (φ : F ⟶ directForms f R) (q : ℕ) :
    surfaceH p q F →ₗ[ℂ] holoModuleH V R q := by
  cases q with
  | zero =>
    exact (holoModuleAtZero V R).symm.toLinearMap.comp
      ((analyticSectionMap p f h φ).comp (OpenCech.atZero (RingHom.id ℂ) p F).toLinearMap)
  | succ n =>
    let e := ModuleCat.restrictScalarsComp'App (RingHom.id ℂ) (baseRingHom ℂ p)
      (baseRingHom ℂ p) rfl
      (((Stacks.Cohomology.moduleGlobalSections X.toRingedSpace).rightDerived (n+1)).obj F)
    exact (e.inv ≫ scalarCohomologyMap f (baseRingHom ℂ p) (holoScalars V)
      (scalar_square p f h) (G := F) (F := holoModuleSheaf V R) φ (n+1)).hom

theorem analyticCohomologyMap_zero (φ : F ⟶ directForms f R) (a : surfaceH p 0 F) :
    holoModuleAtZero V R (analyticCohomologyMap p f h φ 0 a) =
      analyticSectionMap p f h φ (OpenCech.atZero (RingHom.id ℂ) p F a) :=
  (holoModuleAtZero V R).apply_symm_apply _

theorem functionMap_constants (z : ℂ) :
    analyticSectionMap p f h (functionMorphism f) (scalarSections p z) =
      holoConstant (⊤ : Opens V) z := by
  calc
    analyticSectionMap p f h (functionMorphism f) (scalarSections p z) =
        (show formModule functionLaw (⊤ : Opens V) from
          holomorphicValue f ⊤ (baseRingHom ℂ p z)) := rfl
    _ = (show formModule functionLaw (⊤ : Opens V) from holoScalars V z) :=
      congrArg (fun c : holoRing (⊤ : Opens V) =>
        (show formModule functionLaw (⊤ : Opens V) from c)) (h z)
    _ = holoConstant (⊤ : Opens V) z := rfl

theorem functionMap_zero_bijective [IsProper p] [GeometricallyReduced p]
    [GeometricallyConnected p] [CompactSpace V] [ConnectedSpace V] :
    Function.Bijective (analyticCohomologyMap p f h (functionMorphism f) 0) := by
  have b : Function.Bijective (analyticSectionMap p f h (functionMorphism f)) := by
    constructor
    · intro a b hab
      obtain ⟨z, rfl⟩ := (scalarSections_bijective p).2 a
      obtain ⟨w, rfl⟩ := (scalarSections_bijective p).2 b
      rw [functionMap_constants, functionMap_constants] at hab
      exact congrArg (scalarSections p) ((holoConstant_bijective V).1 hab)
    · intro a
      obtain ⟨z, rfl⟩ := (holoConstant_bijective V).2 a
      exact ⟨scalarSections p z, functionMap_constants p f h z⟩
  exact (holoModuleAtZero V functionLaw).symm.bijective.comp
    (b.comp (OpenCech.atZero (RingHom.id ℂ) p (structureModule X)).bijective)

end QHD.StacksBridge.HodgeComparison
