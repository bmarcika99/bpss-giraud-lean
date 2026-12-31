import StacksFrontier.Topology.Sheaves.Cohomology.HigherDirectImage.FunctorialityOfCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen
import StacksFrontier.Homology.DerivedIndexing.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The cohomology map of a morphism of ringed spaces

Transport the Stacks map for a morphism G ⟶ f_* F to the right derived
functors of evaluation at the top open. Restriction of scalars is exact,
so this works without acyclicity assumptions on the direct image.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Stacks.Cohomology

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation

variable {A B : RingedSpace.{u,u}} (f : A ⟶ B)

def ringedSectionsIso (Z : RingedSpace.{u,u}) (q : ℕ) :
    (Stacks.Cohomology.moduleGlobalSections Z).rightDerived q ≅
      spaceModuleCohomology Z (q : ℤ) :=
  Stacks.DerivedIndexing.rightDerivedIso (Stacks.Cohomology.moduleGlobalSections Z) q

def ringedSectionsAlongIso (q : ℕ) :
    (Stacks.Cohomology.moduleGlobalSections A).rightDerived q ⋙ restrictGlobalScalars f ≅
      moduleCohomologyAlong f (q : ℤ) := by
  let R := restrictGlobalScalars f
  letI : R.Additive := ⟨by intros; rfl⟩
  letI : R.PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS =>
      (ShortComplex.moduleCat_exact_iff (S.map R)).2
        ((ShortComplex.moduleCat_exact_iff S).1 hS)
  let H := Stacks.Cohomology.moduleGlobalSections A
  exact Stacks.Cohomology.ModuleComparison.rightDerivedCompIso H R (H ⋙ R) (Iso.refl _) q ≪≫
    Stacks.DerivedIndexing.rightDerivedIso (H ⋙ R) q

variable {G G' : Modules B} {F F' : Modules A}

def ringedCohomologyMap (φ : G ⟶ (pushforward f).obj F) (q : ℕ) :
    ((Stacks.Cohomology.moduleGlobalSections B).rightDerived q).obj G ⟶
      (restrictGlobalScalars f).obj
        (((Stacks.Cohomology.moduleGlobalSections A).rightDerived q).obj F) :=
  (ringedSectionsIso B q).hom.app G ≫ moduleCohomologyMap f (q : ℤ) φ ≫
    (ringedSectionsAlongIso f q).inv.app F

theorem ringedCohomologyMap_pre (a : G' ⟶ G) (φ : G ⟶ (pushforward f).obj F) (q : ℕ) :
    ((Stacks.Cohomology.moduleGlobalSections B).rightDerived q).map a ≫
      ringedCohomologyMap f φ q = ringedCohomologyMap f (a ≫ φ) q := by
  unfold ringedCohomologyMap
  rw [← Category.assoc, (ringedSectionsIso B q).hom.naturality, Category.assoc,
    ← Category.assoc ((spaceModuleCohomology B (q : ℤ)).map a),
    moduleCohomologyMap_comp_left]

theorem ringedCohomologyMap_post (φ : G ⟶ (pushforward f).obj F) (b : F ⟶ F') (q : ℕ) :
    ringedCohomologyMap f φ q ≫
        ((Stacks.Cohomology.moduleGlobalSections A).rightDerived q ⋙
          restrictGlobalScalars f).map b =
      ringedCohomologyMap f (φ ≫ (pushforward f).map b) q := by
  unfold ringedCohomologyMap
  rw [Category.assoc, Category.assoc, ← (ringedSectionsAlongIso f q).inv.naturality,
    ← Category.assoc (moduleCohomologyMap f _ φ), moduleCohomologyMap_comp_right]

def scalarCohomologyMap {K : Type u} [CommRing K]
    (ρ : K →+* (ringCatSheaf B).obj.obj (op ⊤))
    (σ : K →+* (ringCatSheaf A).obj.obj (op ⊤))
    (h : σ = (globalSectionsRingHom f).hom.comp ρ)
    (φ : G ⟶ (pushforward f).obj F) (q : ℕ) :
    (ModuleCat.restrictScalars ρ).obj
        (((Stacks.Cohomology.moduleGlobalSections B).rightDerived q).obj G) ⟶
      (ModuleCat.restrictScalars σ).obj
        (((Stacks.Cohomology.moduleGlobalSections A).rightDerived q).obj F) :=
  (ModuleCat.restrictScalars ρ).map (ringedCohomologyMap f φ q) ≫
    (ModuleCat.restrictScalarsComp'App ρ (globalSectionsRingHom f).hom σ h
      (((Stacks.Cohomology.moduleGlobalSections A).rightDerived q).obj F)).inv

end QHD.StacksBridge.HodgeComparison
