import QHD.StacksBridge.CycleIdealProducts
import QHD.StacksBridge.NestedQuotients

/-!
# The two restriction sequences for adding an effective exceptional cycle

Write J = I_D and I = I_C (one may take C to be a single irreducible
exceptional component). Both sequences live in X.Modules; the finite-cycle
terms are the pushforwards of the actual restrictions to closed subschemes.
Their common layer is the pushforward of (JF)|_C. There is no assumption of
exactness of a tensor functor, and the actual quotient arrows are retained.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

variable {X : Scheme.{u}} (I J : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent]

instance mono_cycleStepInclusion : Mono (cycleStepInclusion I J F) := by
  unfold cycleStepInclusion
  infer_instance

/-- The actual quotient of the two consecutive global twists. -/
abbrev componentLayer : X.Modules := cokernel (C := X.Modules) (cycleStepInclusion I J F)

/-- Identify the quotient with JF/I(JF). -/
def componentLayerIso : componentLayer I J F ≅ cycleQuotient I (cycleTwist J F) :=
  cokernel.mapIso (cycleStepInclusion I J F) (cycleTwistι I (cycleTwist J F))
    (productTwistIso I J F).symm (Iso.refl _) (by simp [cycleStepInclusion])

/-- The component quotient is the pushforward of the actual restriction.
Here thickening I 1 denotes the subscheme of I^1 = I. -/
def componentLayerIsoPushforward : componentLayer I J F ≅
    (Scheme.Modules.pushforward (thickeningι I 1)).obj
      ((Scheme.Modules.pullback (thickeningι I 1)).obj (cycleTwist J F)) := by
  letI : (cycleTwist J F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J 1 F
  exact componentLayerIso I J F ≪≫ quotientIsoThickeningPushforward I 1 (cycleTwist J F)

/-- The same identification, on cohomology and respecting the original
base-ring action. -/
def componentLayerCohomologyIso {A : Type u} [CommRing A]
    (f : X ⟶ Spec (.of A)) (p : ℕ) :
    cohomologyOverBase A f p (componentLayer I J F) ≅
      cohomologyOverBase A (thickeningι I 1 ≫ f) p
        ((Scheme.Modules.pullback (thickeningι I 1)).obj (cycleTwist J F)) := by
  letI : (cycleTwist J F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J 1 F
  let C := (Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p
  exact (ModuleCat.restrictScalars (baseRingHom A f)).mapIso
    (C.mapIso (componentLayerIso I J F)) ≪≫ quotientCohomologyIsoThickening f I 1 p (cycleTwist J F)

/-- 0 -> F(-D-C) -> F(-D) -> i_* (F(-D)|_C) -> 0,
with the last term represented as its canonical cokernel. -/
def globalCycleStep : ShortComplex X.Modules :=
  ShortComplex.mk (cycleStepInclusion I J F)
    (cokernel.π (C := X.Modules) (cycleStepInclusion I J F)) (cokernel.condition _)

theorem globalCycleStep_shortExact : (globalCycleStep I J F).ShortExact :=
  ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (cycleStepInclusion I J F)

/-- 0 -> i_* (F(-D)|_C) -> F|_(D+C) -> F|_D -> 0,
with both restrictions represented as quotient sheaves on X. -/
def finiteCycleStep : ShortComplex X.Modules :=
  NestedQuotients.sequence (cycleStepInclusion I J F) (cycleTwistι J F)
    (cycleTwistι (I * J) F) (cycleStepInclusion_comp_ι I J F)

theorem finiteCycleStep_shortExact : (finiteCycleStep I J F).ShortExact :=
  NestedQuotients.shortExact_sequence _ _ _ (cycleStepInclusion_comp_ι I J F)

@[simp] theorem globalCycleStep_X₁ : (globalCycleStep I J F).X₁ = cycleTwist (I * J) F := rfl
@[simp] theorem globalCycleStep_X₂ : (globalCycleStep I J F).X₂ = cycleTwist J F := rfl
@[simp] theorem globalCycleStep_X₃ : (globalCycleStep I J F).X₃ = componentLayer I J F := rfl
@[simp] theorem finiteCycleStep_X₁ : (finiteCycleStep I J F).X₁ = componentLayer I J F := rfl
@[simp] theorem finiteCycleStep_X₂ : (finiteCycleStep I J F).X₂ = cycleQuotient (I * J) F := rfl
@[simp] theorem finiteCycleStep_X₃ : (finiteCycleStep I J F).X₃ = cycleQuotient J F := rfl

/-- The restriction on finite cycles commutes with the maps from F. -/
@[reassoc]
theorem finiteCycleStep_restriction_π :
    cokernel.π (C := X.Modules) (cycleTwistι (I * J) F) ≫ (finiteCycleStep I J F).g =
      cokernel.π (C := X.Modules) (cycleTwistι J F) :=
  NestedQuotients.π_proj _ _ _ (cycleStepInclusion_comp_ι I J F)

/-- The inclusion of the common layer is the one induced by JF -> F. -/
@[reassoc]
theorem finiteCycleStep_layer_π :
    cokernel.π (C := X.Modules) (cycleStepInclusion I J F) ≫ (finiteCycleStep I J F).f =
      cycleTwistι J F ≫ cokernel.π (C := X.Modules) (cycleTwistι (I * J) F) :=
  NestedQuotients.π_incl _ _ _ (cycleStepInclusion_comp_ι I J F)

/-- The component layer is quasi-coherent; no degree assumption is needed. -/
theorem componentLayer_isQuasicoherent : (componentLayer I J F).IsQuasicoherent := by
  letI : (cycleTwist J F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J 1 F
  have h : (cycleQuotient I (cycleTwist J F)).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (componentLayerIso I J F).symm h

end QHD.StacksBridge

#print axioms QHD.StacksBridge.componentLayerIsoPushforward
#print axioms QHD.StacksBridge.componentLayerCohomologyIso
#print axioms QHD.StacksBridge.globalCycleStep_shortExact
#print axioms QHD.StacksBridge.finiteCycleStep_shortExact
#print axioms QHD.StacksBridge.finiteCycleStep_restriction_π
#print axioms QHD.StacksBridge.finiteCycleStep_layer_π
#print axioms QHD.StacksBridge.componentLayer_isQuasicoherent
