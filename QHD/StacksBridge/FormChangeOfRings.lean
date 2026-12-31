import QHD.StacksBridge.DerivedScalarAction
import QHD.StacksBridge.FormCohomologyShift
import QHD.StacksBridge.SingularCoefficientSheaf

/-! # Changing the coefficient sheaf in ordinary cohomology

Derive the underlying additive sheaf in both cases. Naturality for
multiplication by each constant makes the resulting isomorphism complex
linear, even though the two sheaves of rings need not agree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open Stacks.Cohomology.ModuleComparison

variable {V : TopCat.{0}}
  (O : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0})
  (ρ : scalarPresheaf V ℂ ⟶ (ringSheaf O).obj)

abbrev scalarAtTop : ℂ →+* SectionRing (ringSheaf O) ⊤ :=
  (ρ.app (op ⊤)).hom

abbrev vectorSheaves := _root_.SheafOfModules.{0} (ringSheaf O)

def scalarOnOpen (z : ℂ) (F : vectorSheaves O) (U : (Opens V)ᵒᵖ) :
    F.val.obj U ⟶ F.val.obj U := by
  letI : CommRing ((ringSheaf O).obj.obj U) := inferInstanceAs (CommRing (O.obj.obj U))
  exact ModuleCat.ofHom
    { toFun := fun x => ρ.app U z • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => smul_comm (ρ.app U z) r x }

def scalarOnModule (z : ℂ) (F : vectorSheaves O) : F ⟶ F where
  val := {
    app := scalarOnOpen O ρ z F
    naturality := by
      intro U D f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have h : ρ.app D z = (ringSheaf O).obj.map f (ρ.app U z) :=
        ConcreteCategory.congr_hom (ρ.naturality f) z
      exact (congrArg (fun r : (ringSheaf O).obj.obj D =>
        r • (show F.val.obj D from F.val.map f x)) h).trans
          (F.val.map_smul f (ρ.app U z) x).symm }

def scalarOnModules (z : ℂ) : 𝟭 (vectorSheaves O) ⟶ 𝟭 (vectorSheaves O) where
  app := scalarOnModule O ρ z
  naturality := by
    intro F G f
    apply _root_.SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (map_smul (f.val.app U).hom (ρ.app U z) x).symm

abbrev underlyingH (V : TopCat.{0}) (q : ℕ) :=
  ((sheafSections (Opens.grothendieckTopology V) AddCommGrpCat.{0}).obj (op ⊤)).rightDerived q

abbrev forgottenH (q : ℕ) :=
  (_root_.SheafOfModules.evaluation.{0} (ringSheaf O) (op ⊤)).rightDerived q ⋙
    forget₂ (ModuleCat.{0} ((ringSheaf O).obj.obj (op ⊤))) AddCommGrpCat.{0}

def forgetSectionsIso (q : ℕ) :
    forgottenH O q ≅ _root_.SheafOfModules.toSheaf (ringSheaf O) ⋙ underlyingH V q :=
  rightDerivedEvaluationForgetIso (ringSheaf O) ⊤ q ≪≫
    underlyingSectionsIso (ringSheaf O) ⊤ q

theorem scalarOnCohomology (z : ℂ) (F : vectorSheaves O) (q : ℕ)
    (x : sectionsH O (scalarAtTop O ρ) F q) :
    (forgottenH O q).map (scalarOnModule O ρ z F) x = z • x :=
  rightDerived_scalar (_root_.SheafOfModules.evaluation.{0} (ringSheaf O) (op ⊤))
    (scalarOnModules O ρ z) (ρ.app (op ⊤) z) (fun _ _ => rfl) F q x

variable (P : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0})
  (σ : scalarPresheaf V ℂ ⟶ (ringSheaf P).obj)
  (F : vectorSheaves O) (G : vectorSheaves P)
  (e : (_root_.SheafOfModules.toSheaf _).obj F ≅ (_root_.SheafOfModules.toSheaf _).obj G)

def additiveChangeOfRings (q : ℕ) : (forgottenH O q).obj F ≅ (forgottenH P q).obj G :=
  (forgetSectionsIso O q).app F ≪≫ (underlyingH V q).mapIso e ≪≫
    ((forgetSectionsIso P q).app G).symm

theorem additiveChangeOfRings_comm (q : ℕ) (f : F ⟶ F) (g : G ⟶ G)
    (he : (_root_.SheafOfModules.toSheaf _).map f ≫ e.hom =
      e.hom ≫ (_root_.SheafOfModules.toSheaf _).map g) :
    (forgottenH O q).map f ≫ (additiveChangeOfRings O P F G e q).hom =
      (additiveChangeOfRings O P F G e q).hom ≫ (forgottenH P q).map g := by
  let A := _root_.SheafOfModules.toSheaf (ringSheaf O)
  let B := _root_.SheafOfModules.toSheaf (ringSheaf P)
  let H := underlyingH V q
  let a := (forgetSectionsIso O q).hom.app F
  let b := (forgetSectionsIso P q).inv.app G
  have ha : (forgottenH O q).map f ≫ a = a ≫ H.map (A.map f) :=
    (forgetSectionsIso O q).hom.naturality f
  have hb : H.map (B.map g) ≫ b = b ≫ (forgottenH P q).map g :=
    (forgetSectionsIso P q).inv.naturality g
  have h : H.map (A.map f) ≫ H.map e.hom = H.map e.hom ≫ H.map (B.map g) := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg (fun k : A.obj F ⟶ B.obj G => H.map k) he
  change (forgottenH O q).map f ≫ a ≫ H.map e.hom ≫ b =
    (a ≫ H.map e.hom ≫ b) ≫ (forgottenH P q).map g
  simp only [Category.assoc]
  rw [← Category.assoc ((forgottenH O q).map f) a, ha,
    Category.assoc, ← Category.assoc (H.map (A.map f)) (H.map e.hom), h,
    Category.assoc (H.map e.hom) (H.map (B.map g)), hb]

def linearChangeOfRings
    (he : ∀ z, (_root_.SheafOfModules.toSheaf _).map (scalarOnModule O ρ z F) ≫ e.hom =
      e.hom ≫ (_root_.SheafOfModules.toSheaf _).map (scalarOnModule P σ z G)) (q : ℕ) :
    sectionsH O (scalarAtTop O ρ) F q ≃ₗ[ℂ] sectionsH P (scalarAtTop P σ) G q := by
  let b := additiveChangeOfRings O P F G e q
  let m : sectionsH O (scalarAtTop O ρ) F q →ₗ[ℂ] sectionsH P (scalarAtTop P σ) G q :=
    { toFun := fun x => b.hom x
      map_add' := fun x y => map_add b.hom.hom x y
      map_smul' := by
        intro z x
        have h := ConcreteCategory.congr_hom
          (additiveChangeOfRings_comm O P F G e q (scalarOnModule O ρ z F)
            (scalarOnModule P σ z G) (he z)) x
        exact ((congrArg (fun a => b.hom a) (scalarOnCohomology O ρ z F q x)).symm.trans h).trans
          (scalarOnCohomology P σ z G q (b.hom x)) }
  exact LinearEquiv.ofBijective m (ConcreteCategory.bijective_of_isIso b.hom)

end QHD.StacksBridge.HodgeComparison
