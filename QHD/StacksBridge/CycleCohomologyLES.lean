import QHD.StacksBridge.CycleRestrictionSequences

/-!
# The actual long exact cohomology sequences of the cycle steps

The maps are the right derived maps of global sections and the connecting
morphisms of the existing Stacks cohomological delta functor. They are read
as A-linear maps using the same scalar restriction as formal functions.
The two-affine cover proves the final surjectivity, not a dimension axiom.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

section LES

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
variable (S : ShortComplex X.Modules) (hS : S.ShortExact)

/-- The actual connecting morphism, linear over the original base ring. -/
def cycleConnecting (p : ℕ) :
    cohomologyOverBase A f p S.X₃ ⟶ cohomologyOverBase A f (p + 1) S.X₁ :=
  (ModuleCat.restrictScalars (baseRingHom A f)).map ((cohomologyDeltaFunctor X).δ hS p)

include hS

/-- Exactness at H^p(S.X₂). -/
theorem cycle_cohomology_exact_map (p : ℕ) :
    Function.Exact (cohomologyOverBaseMap A f p S.f).hom
      (cohomologyOverBaseMap A f p S.g).hom := by
  exact fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((cohomologyDeltaFunctor X).exact_map hS p)) x

/-- Exactness at H^p(S.X₃). -/
theorem cycle_cohomology_exact_δ₁ (p : ℕ) :
    Function.Exact (cohomologyOverBaseMap A f p S.g).hom
      (cycleConnecting f S hS p).hom := by
  exact fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((cohomologyDeltaFunctor X).exact_δ₁ hS p)) x

/-- Exactness at H^(p+1)(S.X₁). -/
theorem cycle_cohomology_exact_δ₂ (p : ℕ) :
    Function.Exact (cycleConnecting f S hS p).hom
      (cohomologyOverBaseMap A f (p + 1) S.f).hom := by
  exact fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((cohomologyDeltaFunctor X).exact_δ₂ hS p)) x

/-- The sequence begins with an injection on H^0. -/
theorem cycle_cohomology_h0_injective :
    Function.Injective (cohomologyOverBaseMap A f 0 S.f).hom := by
  have h := (cohomologyDeltaFunctor X).mono_map_f hS
  exact (ModuleCat.mono_iff_injective
    (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived 0).map S.f)).mp h

/-- Vanishing of H^(p+1) of the first term makes the H^p restriction
surjective. The higher vanishing will be supplied by the two-affine theorem. -/
theorem cycle_cohomology_surjective_of_isZero (p : ℕ)
    (hz : IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived (p + 1)).obj S.X₁)) :
    Function.Surjective (cohomologyOverBaseMap A f p S.g).hom := by
  intro y
  letI : (ModuleCat.restrictScalars (baseRingHom A f)).Additive := ⟨by intros; rfl⟩
  have hz' : IsZero (cohomologyOverBase A f (p + 1) S.X₁) :=
    Functor.map_isZero (ModuleCat.restrictScalars (baseRingHom A f)) hz
  letI : Subsingleton ↑(cohomologyOverBase A f (p + 1) S.X₁) :=
    ModuleCat.subsingleton_of_isZero hz'
  have hy : (cycleConnecting f S hS p).hom y = 0 := Subsingleton.elim _ _
  exact (cycle_cohomology_exact_δ₁ f S hS p y).mp hy

end LES

section Resolution

variable {A : Type u} [CommRing A] [hlocal : IsLocalRing A] [hnoeth : IsNoetherianRing A]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [hproper : IsProper f]
variable (I J : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent]
variable (hproj : HasProjectiveEmbedding A X)
variable (hclosed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)

include hlocal hnoeth hproper hproj hclosed

/-- The H^1 map from the larger cycle to the smaller one is surjective. -/
theorem finiteCycleStep_h1_surjective :
    Function.Surjective (cohomologyOverBaseMap A f 1 (finiteCycleStep I J F).g).hom := by
  apply cycle_cohomology_surjective_of_isZero f (finiteCycleStep I J F)
    (finiteCycleStep_shortExact I J F) 1
  change IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived 2).obj
    (componentLayer I J F))
  letI : (componentLayer I J F).IsQuasicoherent := componentLayer_isQuasicoherent I J F
  exact isZero_cohomology_two_le_of_projective f hproj hclosed _ 2 le_rfl

/-- The global H^1 restriction to the component is also surjective. -/
theorem globalCycleStep_h1_surjective :
    Function.Surjective (cohomologyOverBaseMap A f 1 (globalCycleStep I J F).g).hom := by
  apply cycle_cohomology_surjective_of_isZero f (globalCycleStep I J F)
    (globalCycleStep_shortExact I J F) 1
  change IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived 2).obj
    (cycleTwist (I * J) F))
  letI : (cycleTwist (I * J) F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple (I * J) 1 F
  exact isZero_cohomology_two_le_of_projective f hproj hclosed _ 2 le_rfl

end Resolution

end QHD.StacksBridge

#print axioms QHD.StacksBridge.cycleConnecting
#print axioms QHD.StacksBridge.cycle_cohomology_exact_map
#print axioms QHD.StacksBridge.cycle_cohomology_exact_δ₁
#print axioms QHD.StacksBridge.cycle_cohomology_exact_δ₂
#print axioms QHD.StacksBridge.cycle_cohomology_h0_injective
#print axioms QHD.StacksBridge.cycle_cohomology_surjective_of_isZero
#print axioms QHD.StacksBridge.finiteCycleStep_h1_surjective
#print axioms QHD.StacksBridge.globalCycleStep_h1_surjective
