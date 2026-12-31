import QHD.StacksBridge.DerivedFirstEdge

/-! # Injectivity in degree one for a map over a ringed space

Separate the map on the base, controlled by the cokernel sheaf, from
the canonical map out of the cohomology of the direct image.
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

theorem first_map_mono_of_quotient {D C : Type*} [Category* D] [Category* C]
    [Abelian D] [Abelian C] [EnoughInjectives D]
    (L : D ⥤ C) [L.Additive] [PreservesFiniteLimits L]
    {G H Q : D} (i : G ⟶ H) (π : H ⟶ Q) (w : i ≫ π = 0)
    (hs : (ShortComplex.mk i π w).ShortExact) (hz : IsZero (L.obj Q)) :
    CategoryTheory.Mono ((L.rightDerived 1).map i) := by
  let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  have h₀ : IsZero ((L.rightDerived 0).obj Q) :=
    hz.of_iso (L.rightDerivedZeroIsoSelf.app Q)
  have hd : E.δ hs 0 = 0 :=
    (show IsZero ((E.functor 0).obj Q) from h₀).eq_of_src _ _
  exact (ShortComplex.exact_iff_mono _ hd).mp (E.exact_δ₂ hs 0)

-- Prove the categorical calculation before specializing to the derived
-- category, where the cohomology functor aliases obstruct rewriting.
private theorem mapped_unit_edge_mono {D₀ D₁ D₂ D₃ : Type*}
    [Category* D₀] [Category* D₁] [Category* D₂] [Category* D₃]
    (S : D₀ ⥤ D₁) (L : D₁ ⥤ D₂) (H : D₂ ⥤ D₃)
    (M : D₀) {N : D₁} {P : D₂}
    (a : S.obj M ⟶ N) (b : L.obj N ⟶ P)
    (ha : CategoryTheory.Mono (H.map (L.map a))) (hb : IsIso b) :
    CategoryTheory.Mono (H.map (L.map (S.map (𝟙 M) ≫ a) ≫ b)) := by
  letI := ha
  letI := hb
  rw [S.map_id, Category.id_comp, H.map_comp]
  infer_instance

variable {A B : RingedSpace.{u,u}} (f : A ⟶ B) {G : Modules B} {F : Modules A}

theorem module_first_edge_mono (F : Modules A) :
    CategoryTheory.Mono (moduleCohomologyMap f 1 (F := F)
      (𝟙 ((pushforward f).obj F))) := by
  letI : (pushforward f).IsRightAdjoint := (pullbackPushforwardAdjunction f).isRightAdjoint
  letI : PreservesFiniteLimits (pushforward f) := inferInstance
  have hm : CategoryTheory.Mono
      ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} ((ringCatSheaf B).obj.obj (op ⊤))) 1).map
        ((derivedModuleGlobalSections B).map ((singleRightDerivedUnit (pushforward f)).app F))) :=
    (derived_unit_low_degrees (pushforward f) (Stacks.Cohomology.moduleGlobalSections B) F).2
  exact mapped_unit_edge_mono
    (DerivedCategory.Plus.singleFunctor (Modules B) 0)
    (derivedModuleGlobalSections B)
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} ((ringCatSheaf B).obj.obj (op ⊤))) 1)
    ((pushforward f).obj F) ((singleRightDerivedUnit (pushforward f)).app F)
    ((derivedGlobalSectionsComparison f).inv.app ((DerivedCategory.Plus.singleFunctor (Modules A) 0).obj F))
    hm inferInstance

theorem ringed_first_edge_mono (F : Modules A) :
    CategoryTheory.Mono (ringedCohomologyMap f (F := F)
      (𝟙 ((pushforward f).obj F)) 1) := by
  haveI : CategoryTheory.Mono (moduleCohomologyMap f ((1 : ℕ) : ℤ)
      (F := F) (𝟙 ((pushforward f).obj F))) := module_first_edge_mono f F
  unfold ringedCohomologyMap
  infer_instance

theorem ringed_first_mono (φ : G ⟶ (pushforward f).obj F) {Q : Modules B}
    (π : (pushforward f).obj F ⟶ Q) (w : φ ≫ π = 0) (hs : (ShortComplex.mk φ π w).ShortExact)
    (hz : Subsingleton ((Stacks.Cohomology.moduleGlobalSections B).obj Q)) :
    CategoryTheory.Mono (ringedCohomologyMap f φ 1) := by
  let L := Stacks.Cohomology.moduleGlobalSections B
  letI : PreservesFiniteLimits L := inferInstanceAs
    (PreservesFiniteLimits (_root_.SheafOfModules.evaluation (ringCatSheaf B) (op ⊤)))
  haveI : CategoryTheory.Mono ((L.rightDerived 1).map φ) :=
    first_map_mono_of_quotient L φ π w hs (ModuleCat.isZero_iff_subsingleton.mpr hz)
  haveI := ringed_first_edge_mono f F
  have e := ringedCohomologyMap_pre f (F := F) φ (𝟙 ((pushforward f).obj F)) 1
  rw [Category.comp_id] at e
  rw [← e]
  infer_instance

end QHD.StacksBridge.HodgeComparison
