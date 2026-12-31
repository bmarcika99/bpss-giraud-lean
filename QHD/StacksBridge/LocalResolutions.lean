import QHD.StacksBridge.HypercohomologyEuler
import StacksFrontier.Topology.Sheaves.Modules.StalkAcyclic

/-! # Comparing resolutions on the topological space of a surface

The intended coefficient sheaf O is the sheaf of locally constant
L-valued functions. Both augmentations are tested on stalks.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open Stacks.Cohomology.CechSheaf (abSheaf)

variable {V : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology V) CommRingCat.{u})
  {L : Type u} [Field L] (ρ : L →+* SectionRing (ringSheaf O) ⊤)

abbrev coefficients : Resolution O :=
  singlePlus O (_root_.SheafOfModules.unit (ringSheaf O)) 0

def LocallyIso {A B : Resolution O} (f : A ⟶ B) : Prop :=
  ∀ x : V, QuasiIso
    (((AlgebraicGeometry.SheafOfModules.stalkFunctor (ringSheaf O) x).mapHomologicalComplex
      (ComplexShape.up ℤ)).map f.hom)

def localEquiv {A B : Resolution O} (f : A ⟶ B) (hf : LocallyIso O f) (n : ℤ) :
    hypercohomologyK O ρ A n ≃ₗ[L] hypercohomologyK O ρ B n := by
  letI : QuasiIso f.hom :=
    AlgebraicGeometry.SheafOfModules.quasiIso_of_forall_stalk_quasiIso (ringSheaf O) f.hom hf
  letI : IsIso ((Stacks.Cech.Linear.derivedSectionsFunctor V (ringSheaf O) ⊤).map f) :=
    Stacks.Cech.Linear.derivedSectionsFunctor_map_isIso V (ringSheaf O) ⊤ f
  letI : IsIso (hypercohomologyMap O f n) :=
    Functor.map_isIso (DerivedCategory.homologyFunctor _ n) _
  exact ((ModuleCat.restrictScalars ρ).mapIso (asIso (hypercohomologyMap O f n))).toLinearEquiv

abbrev rawSections (S : Resolution O) :=
  (Stacks.Cech.Linear.sectionsComplexFunctor V (ringSheaf O) ⊤).obj S.obj

abbrev sectionsL (S : Resolution O) : CochainComplex (ModuleCat.{u} L) ℤ :=
  ((ModuleCat.restrictScalars ρ).mapHomologicalComplex (ComplexShape.up ℤ)).obj (rawSections O S)

def flasqueEquiv (S : Resolution O) (fl : ∀ i : ℤ, (abSheaf (S.obj.X i)).IsFlasque)
    (n : ℤ) : (sectionsL O ρ S).homology n ≃ₗ[L] hypercohomologyK O ρ S n := by
  have hIso : IsIso (Stacks.Cech.Linear.sectionsToDerived V (ringSheaf O) ⊤ S) :=
    Stacks.Cech.Linear.isIso_sectionsToDerived_of_isFlasque V (ringSheaf O) ⊤ S fl
  let e : (rawSections O S).homology n ≅ hypercohomology O S n :=
    ((DerivedCategory.homologyFunctorFactors _ n).app (rawSections O S)).symm ≪≫
      (DerivedCategory.homologyFunctor _ n).mapIso
        (@asIso _ _ _ _ (Stacks.Cech.Linear.sectionsToDerived V (ringSheaf O) ⊤ S) hIso)
  letI : (ModuleCat.restrictScalars.{u} ρ).PreservesHomology :=
    Stacks.Cohomology.CechAcyclic.preservesHomology_restrictScalars ρ
  let t : (sectionsL O ρ S).homology n ≅
      (ModuleCat.restrictScalars ρ).obj ((rawSections O S).homology n) :=
    ((rawSections O S).sc n).mapHomologyIso (ModuleCat.restrictScalars ρ)
  exact (t ≪≫ (ModuleCat.restrictScalars ρ).mapIso e).toLinearEquiv

/-- The two resolutions only have to agree with the same coefficient
sheaf locally. No map from holomorphic forms to cochains is required. -/
def resolutionEquiv {A S : Resolution O}
    (α : coefficients O ⟶ A) (η : coefficients O ⟶ S)
    (ha : LocallyIso O α) (hs : LocallyIso O η)
    (fl : ∀ i : ℤ, (abSheaf (S.obj.X i)).IsFlasque) (n : ℤ) :
    hypercohomologyK O ρ A n ≃ₗ[L] (sectionsL O ρ S).homology n :=
  (localEquiv O ρ α ha n).symm.trans
    ((localEquiv O ρ η hs n).trans (flasqueEquiv O ρ S fl n).symm)

end QHD.StacksBridge.HodgeComparison
