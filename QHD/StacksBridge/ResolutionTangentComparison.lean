import QHD.StacksBridge.ResolutionLeray
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.Modules.AffineSections
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamification.UnitMapExtension
import StacksFrontier.AlgebraicGeometry.Properties.NormalDepthTwo
import StacksFrontier.AlgebraicGeometry.Reflexive.ExtensionChain.Depth
import StacksFrontier.AlgebraicGeometry.ReflexiveHull.DualStalk
import StacksFrontier.AlgebraicGeometry.StalkFiniteType.FlatFinitePresentation

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 600000

variable {K : Type u} [Field K] {Y Z : Scheme.{u}}
variable (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
variable [LocallyOfFinitePresentation p]
variable [LocallyOfFinitePresentation (ρ ≫ p)]

/-- The tangent sheaf of a finite-presentation morphism to a field is reflexive
on an integral locally Noetherian scheme. -/
theorem tangent_isReflexive [IsIntegral Y] [IsLocallyNoetherian Y] :
    IsReflexive (tangentSheaf p) := by
  let F : Y.Modules := p.relativeDifferentials
  letI : F.IsFinitePresentation :=
    Scheme.Hom.isFinitePresentation_relativeDifferentials p
  letI : F.IsFiniteType :=
    Stacks.StalkFiniteType.isFiniteType_of_isFinitePresentation F
  letI : (dualSheaf F).IsFinitePresentation := relativeTangent_presented p
  letI : (dualSheaf F).IsCoherent := relativeTangent_coherent p
  letI : (dualSheaf (dualSheaf F)).IsFinitePresentation :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isFinitePresentation_dualSheaf (dualSheaf F)
  exact Stacks.AlgebraicGeometry.ReflexiveModules.isReflexive_dualSheaf_of_isFinitePresentation
    Y F

/-- Reflexivity transfers the normal local-ring depth bound to the target
tangent sheaf. -/
theorem tangent_depth_two_of_local_dim
    [IsIntegral Y] [IsNormal Y] [IsLocallyNoetherian Y]
    (U : Y.Opens)
    (hdim : ∀ y : Y, y ∉ U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y)) :
    ∀ y : Y, y ∉ U →
      (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y)
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (TopCat.Presheaf.stalk (C := Ab.{u}) (tangentSheaf p).val.presheaf y) := by
  letI : (tangentSheaf p).IsCoherent := relativeTangent_coherent p
  have htan : IsReflexive (tangentSheaf p) := tangent_isReflexive p
  intro y hy
  have hring : (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y)
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y) :=
    AlgebraicGeometry.two_le_depth_stalk_of_two_le_ringKrullDim y (hdim y hy)
  exact Stacks.AlgebraicGeometry.ReflexiveModules.depth_stalk_ge_two_of_isReflexive
    (tangentSheaf p) htan y hring

/-- On an open where rho is an isomorphism, the restriction of its
pushforward tangent sheaf identifies with the target tangent sheaf. -/
noncomputable def resolutionTangentRestrictionIso
    (U : Y.Opens) (away : IsIso (ρ ∣_ U)) :
    (Scheme.Modules.restrictFunctor U.ι).obj
        ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) ≅
      (Scheme.Modules.restrictFunctor U.ι).obj (tangentSheaf p) := by
  let V : Z.Opens := ρ ⁻¹ᵁ U
  let j : V.toScheme ⟶ Z := V.ι
  let h : V.toScheme ⟶ U.toScheme := ρ ∣_ U
  let pU : U.toScheme ⟶ Spec (.of K) := U.ι ≫ p
  let pZ : Z ⟶ Spec (.of K) := ρ ≫ p
  letI : IsIso h := away
  let hIso : V.toScheme ≅ U.toScheme := asIso h
  letI : LocallyOfFinitePresentation pU := by
    dsimp [pU]
    infer_instance
  have hcomp : h ≫ pU = j ≫ pZ := by
    have hι : h ≫ U.ι = j ≫ ρ := by
      dsimp [h, j, V]
      exact morphismRestrict_ι ρ U
    simpa [pU, pZ, Category.assoc] using
      congrArg (fun q => q ≫ p) hι
  let eU : (Scheme.Modules.restrictFunctor U.ι).obj (tangentSheaf p) ≅
      tangentSheaf pU :=
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (tangentSheaf p) ≪≫
      tangent_flat_preimmersion U.ι p
  let eZ : (Scheme.Modules.restrictFunctor j).obj (tangentSheaf pZ) ≅
      tangentSheaf (j ≫ pZ) :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app (tangentSheaf pZ) ≪≫
      tangent_flat_preimmersion j pZ
  let eH : (Scheme.Modules.pullback h).obj (tangentSheaf pU) ≅
      tangentSheaf (h ≫ pU) :=
    tangent_flat_preimmersion h pU
  let eComp : tangentSheaf (j ≫ pZ) ≅ tangentSheaf (h ≫ pU) :=
    eqToIso (congrArg tangentSheaf hcomp.symm)
  let eV : (Scheme.Modules.restrictFunctor j).obj (tangentSheaf pZ) ≅
      (Scheme.Modules.pullback h).obj
        ((Scheme.Modules.restrictFunctor U.ι).obj (tangentSheaf p)) :=
    eZ ≪≫ eComp ≪≫ eH.symm ≪≫
      (Scheme.Modules.pullback h).mapIso eU.symm
  exact
    (Stacks.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso ρ U).app
        (tangentSheaf pZ) ≪≫
      (Scheme.Modules.pushforward h).mapIso eV ≪≫
      (Scheme.Modules.pushforward h).mapIso
        ((Scheme.Modules.pullbackIsoPushforward hIso.symm).app
          ((Scheme.Modules.restrictFunctor U.ι).obj (tangentSheaf p))) ≪≫
      (Scheme.Modules.pushforwardComp hIso.inv h).app
        ((Scheme.Modules.restrictFunctor U.ι).obj (tangentSheaf p)) ≪≫
      (Scheme.Modules.pushforwardCongr hIso.inv_hom_id).app
        ((Scheme.Modules.restrictFunctor U.ι).obj (tangentSheaf p)) ≪≫
      (Scheme.Modules.pushforwardId U.toScheme).app
        ((Scheme.Modules.restrictFunctor U.ι).obj (tangentSheaf p))

/-- Extend the tangent comparison from the open isomorphism locus. -/
theorem exists_resolution_tangent_comparison
    [IsLocallyNoetherian Y]
    (U : Y.Opens) (away : IsIso (ρ ∣_ U))
    (hdepth : ∀ y : Y, y ∉ U →
      (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y)
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk y))
        (TopCat.Presheaf.stalk (C := Ab.{u}) (tangentSheaf p).val.presheaf y)) :
    ∃ φ : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
        tangentSheaf p,
      (Scheme.Modules.restrictFunctor U.ι).map φ =
        (resolutionTangentRestrictionIso p ρ U away).hom := by
  letI : (tangentSheaf p).IsCoherent := relativeTangent_coherent p
  exact Stacks.PurityRamification.exists_hom_restrict_eq_of_two_le_depth
    U hdepth (resolutionTangentRestrictionIso p ρ U away).hom

/-- For a normal integral surface target, the local dimension bound supplies
the depth hypothesis automatically.  The resulting comparison is a global
morphism, not an asserted isomorphism at the exceptional point. -/
theorem exists_resolution_tangent_comparison_of_normal_surface
    [IsIntegral Y] [IsNormal Y] [IsLocallyNoetherian Y]
    (U : Y.Opens) (away : IsIso (ρ ∣_ U))
    (hdim : ∀ y : Y, y ∉ U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y)) :
    ∃ φ : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
        tangentSheaf p,
      (Scheme.Modules.restrictFunctor U.ι).map φ =
        (resolutionTangentRestrictionIso p ρ U away).hom :=
  exists_resolution_tangent_comparison p ρ U away
    (tangent_depth_two_of_local_dim p U hdim)

end QHD.StacksBridge.Leray

end
