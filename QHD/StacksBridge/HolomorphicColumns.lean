import QHD.StacksBridge.HolomorphicGluing
import QHD.StacksBridge.HolomorphicConstants
import QHD.StacksBridge.HolomorphicFrames
import QHD.StacksBridge.FormCohomologyShift
import QHD.StacksBridge.HolomorphicDeRham

/-! # The three analytic columns and their global sections -/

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

open scoped Manifold ContDiff

variable (V : TopCat.{0}) [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : FormLaw E)

abbrev formCohomology (q : ℕ) : ModuleCat.{0} ℂ :=
  sectionsH (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicForms V R) q

def formCohomology_zero :
    formCohomology V R 0 ≃ₗ[ℂ] formModule R (⊤ : Opens V) :=
  (sectionsH_zero (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicForms V R)).trans
    (formUnitEquiv R V ⊤).symm

def analyticConstants [CompactSpace V] [ConnectedSpace V] :
    ℂ ≃ₗ[ℂ] formCohomology V functionLaw 0 :=
  (holoConstantsEquiv V).trans (formCohomology_zero V functionLaw).symm

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

def volumeSectionFrame {U : Opens V} {i : V} (h : ∀ x ∈ U, x ∈ (surfaceChart i).source) :
    formSections volumeLaw V U ≃ₗ[ℂ] formSections functionLaw V U :=
  (formUnitEquiv volumeLaw V U).symm.trans
    ((volumeFrameC h).trans (formUnitEquiv functionLaw V U))

def covectorSectionFrame {U : Opens V} {i : V} (h : ∀ x ∈ U, x ∈ (surfaceChart i).source) :
    formSections covectorLaw V U ≃ₗ[ℂ]
      (formSections functionLaw V U × formSections functionLaw V U) :=
  (formUnitEquiv covectorLaw V U).symm.trans
    ((covectorFrameC h).trans
      (LinearEquiv.prodCongr (formUnitEquiv functionLaw V U) (formUnitEquiv functionLaw V U)))

abbrev holoColumn (i q : ℕ) : ModuleCat.{0} ℂ :=
  gradedGroups (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) i ((q : ℤ) + i)

theorem functionColumn (q : ℕ) :
    Nonempty (formCohomology V functionLaw q ≃ₗ[ℂ] holoColumn V 0 q) :=
  sectionsH_column (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicForms V functionLaw)
    (holomorphicPlus V) 0 q (Iso.refl _)

theorem covectorColumn (q : ℕ) :
    Nonempty (formCohomology V covectorLaw q ≃ₗ[ℂ] holoColumn V 1 q) :=
  sectionsH_column (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicForms V covectorLaw)
    (holomorphicPlus V) 1 q (Iso.refl _)

theorem volumeColumn (q : ℕ) :
    Nonempty (formCohomology V volumeLaw q ≃ₗ[ℂ] holoColumn V 2 q) :=
  sectionsH_column (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicForms V volumeLaw)
    (holomorphicPlus V) 2 q (Iso.refl _)

end QHD.StacksBridge.HodgeComparison
