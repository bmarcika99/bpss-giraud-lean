import QHD.StacksBridge.AnalyticDensePullback
import QHD.StacksBridge.AnalyticSectionDirections
import StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.SchemeModule

/-! # Multiplication on the actual tensor powers

Use a single successor isomorphism in each degree. On a chart of a
nonvanishing section every multiplication is a scalar times the same
linear isomorphism. This gives commutation without comparing different
constructions of an iterated tensor power.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.Cohomology.FormalFunctions (baseRingHom)

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open Stacks.AlgebraicGeometry.GradedAlgebraTwist

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {Y : Scheme.{0}} {L : Y.Modules} [IsInvertibleModule Y L]

section Product

variable (F : Y.Modules)

def localProduct (W : Y.Opens) (x : Γ(F,W)) : Γ(L,W) →ₗ[Γ(Y,W)] Γ(SurfaceRR.tensor F L,W) where
  toFun := Stacks.SheafOfModules.tensorSectionsAt Y.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) (op W) F L x
  map_add' := tensorSectionsAt_add_right Y.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) (op W) F L x
  map_smul' t y := tensorSectionsAt_smul_right Y.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) (op W) F L t x y

def localTimes (s : Γ(L,⊤)) (W : Y.Opens) :
    Γ(F,W) →ₗ[Γ(Y,W)] Γ(SurfaceRR.tensor F L,W) where
  toFun x := localProduct F W x (resT W s)
  map_add' x y := tensorSectionsAt_add_left Y.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) (op W) F L x y (resT W s)
  map_smul' t x := tensorSectionsAt_smul_left Y.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) (op W) F L t x (resT W s)

theorem localTimes_res (s : Γ(L,⊤)) {U W : Y.Opens} (j : W ≤ U) (x : Γ(F,U)) :
    localTimes F s W (regularRes F j x) =
      regularRes (SurfaceRR.tensor F L) j (localTimes F s U x) := by
  exact ((tensorSectionsAt_naturality Y.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y) F L
    (homOfLE j).op x (resT U s)).trans
      (congrArg (localProduct F W (regularRes F j x)) (resM_resT j s))).symm

def tensorBySection (s : Γ(L,⊤)) : F ⟶ SurfaceRR.tensor F L where
  val :=
    { app U := (ModuleCat.homEquiv (M := F.val.obj U)
        (N := (SurfaceRR.tensor F L).val.obj U)).symm (localTimes F s U.unop)
      naturality := by
        intro U W j
        apply ModuleCat.hom_ext
        exact LinearMap.ext (localTimes_res F s j.unop.le) }

end Product

abbrev APow (L : Y.Modules) [IsInvertibleModule Y L] (n : ℕ) :=
  tensorPowModule Y L (n : ℤ)

def powerStep (L : Y.Modules) [IsInvertibleModule Y L] (n : ℕ) :
    APow L (n+1) ≅ SurfaceRR.tensor (APow L n) L :=
  Stacks.RelativeVeryAmple.tensorPowModuleCongr Y L
    (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by rw [Nat.cast_add,Nat.cast_one]) ≪≫
  (tensorPowModuleAddIso Y L (n : ℤ) 1).symm ≪≫
  Stacks.RelativeVeryAmple.tensorModulesMapIso Y (Iso.refl (APow L n)) (tensorPowModuleOneIso Y L)

def sectionStep (s : Γ(L,⊤)) (n : ℕ) : APow L n ⟶ APow L (n+1) :=
  tensorBySection (APow L n) s ≫ (powerStep L n).inv

def localStep (n : ℕ) (W : Y.Opens) (x : Γ(APow L n,W)) :
    Γ(L,W) →ₗ[Γ(Y,W)] Γ(APow L (n+1),W) :=
  ((OpenCech.ev Y W).map (powerStep L n).inv).hom.comp (localProduct (APow L n) W x)

theorem sectionStep_apply (s : Γ(L,⊤)) (n : ℕ) (W : Y.Opens) (x : Γ(APow L n,W)) :
    (sectionStep s n).app W x = localStep n W x (resT W s) := rfl

theorem sectionStep_bijective (s : Γ(L,⊤)) (n : ℕ) :
    BijectiveOver (sectionStep s n) (nvOpen L s) := by
  intro W h
  let e := Stacks.TensorPowerTrivialize.schemeTensorSectionsEquiv (APow L n) L s h
  let i := (OpenCech.ev Y W).map (powerStep L n).inv
  have he : ⇑((sectionStep s n).app W) = i ∘ e := by
    funext x
    exact congrArg i
      (Stacks.TensorPowerTrivialize.schemeTensorSectionsEquiv_apply (APow L n) L s h x).symm
  rw [he]
  exact (ConcreteCategory.bijective_of_isIso i).comp e.bijective

theorem sectionStep_sub (a b : Γ(L,⊤)) (t : Γ(Y,⊤)) (n : ℕ) (W : Y.Opens)
    (x : Γ(APow L n,W)) :
    (sectionStep (b - t • a) n).app W x =
      (sectionStep b n).app W x -
        resO (le_top : W ≤ ⊤) t • (sectionStep a n).app W x := by
  have e : resT W (b - t • a) = resT W b - resO (le_top : W ≤ ⊤) t • resT W a :=
    (map_sub ((L.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom) b (t • a)).trans
      (congrArg (fun y : Γ(L,W) => resT W b - y) (resM_smul le_top t a))
  rw [sectionStep_apply,sectionStep_apply,sectionStep_apply,e,map_sub,map_smul]

theorem sectionStep_on_chart (s u : Γ(L,⊤)) (n : ℕ) {W : Y.Opens} (j : W ≤ nvOpen L u)
    (x : Γ(APow L n,W)) :
    (sectionStep s n).app W x =
      resO j (ratio (id : Γ(L,⊤) → Γ(L,⊤)) u s) • (sectionStep u n).app W x := by
  have e : resO j (ratio (id : Γ(L,⊤) → Γ(L,⊤)) u s) • resT W u = resT W s :=
    resO_ratio_smul (id : Γ(L,⊤) → Γ(L,⊤)) (i := u) j s
  rw [sectionStep_apply,sectionStep_apply,← map_smul,e]

def HasUnitSections (L : Y.Modules) [IsInvertibleModule Y L] : Prop :=
  ∀ y : Y, ∃ u : Γ(L,⊤), y ∈ nvOpen L u

theorem sectionStep_comm (h : HasUnitSections L) (a b : Γ(L,⊤)) (n : ℕ) :
    sectionStep a n ≫ sectionStep b (n+1) = sectionStep b n ≫ sectionStep a (n+1) := by
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro x
  apply TopCat.Presheaf.IsSheaf.section_ext (APow L (n+1+1)).isSheaf
  intro y hy
  obtain ⟨u,hu⟩ := h y
  let W := U ⊓ nvOpen L u
  have j : W ≤ U := inf_le_left
  have k : W ≤ nvOpen L u := inf_le_right
  refine ⟨W,j,⟨hy,hu⟩,?_⟩
  change OpenCech.res (APow L (n+1+1)) j ((sectionStep a n ≫ sectionStep b (n+1)).app U x) =
    OpenCech.res (APow L (n+1+1)) j ((sectionStep b n ≫ sectionStep a (n+1)).app U x)
  rw [← OpenCech.app_res,← OpenCech.app_res]
  rw [OpenCech.comp_apply, OpenCech.comp_apply]
  rw [sectionStep_on_chart b u (n+1) k, sectionStep_on_chart a u n k,
    sectionStep_on_chart a u (n+1) k, sectionStep_on_chart b u n k,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, smul_comm]

end QHD.StacksBridge.Analytification
