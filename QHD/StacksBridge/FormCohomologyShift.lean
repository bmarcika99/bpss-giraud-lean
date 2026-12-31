import QHD.StacksBridge.HypercohomologyEuler
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.SectionsOverAnOpen

/-! # Ordinary cohomology in a shifted column

Use the connecting map of the identity cone, as in AxiomMath/Stacks
HypercohomologyDevissage (Apache-2.0). Both outer groups carry their
action of the global section ring. The cone argument works on any
space and uses no acyclicity hypothesis on covers.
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

open Stacks.Cohomology.RightDerivedBoundary (toSC)

variable {V : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology V) CommRingCat.{u})
  {L : Type u} [Field L] (ρ : L →+* SectionRing (ringSheaf O) ⊤)
  (F : _root_.SheafOfModules.{u} (ringSheaf O))

/-- Ordinary module cohomology, with the indicated coefficient field. -/
abbrev sectionsH (q : ℕ) : ModuleCat.{u} L :=
  (ModuleCat.restrictScalars ρ).obj
    (((_root_.SheafOfModules.evaluation.{u} (ringSheaf O) (op ⊤)).rightDerived q).obj F)

def sectionsH_zero :
    sectionsH O ρ F 0 ≃ₗ[L]
      (ModuleCat.restrictScalars ρ).obj (F.val.obj (op ⊤)) :=
  ((ModuleCat.restrictScalars ρ).mapIso
    ((_root_.SheafOfModules.evaluation.{u} (ringSheaf O) (op ⊤)).rightDerivedZeroIsoSelf.app F)
    ).toLinearEquiv

def sectionsH_single (q : ℕ) :
    sectionsH O ρ F q ≃ₗ[L] hypercohomologyK O ρ (singlePlus O F 0) q :=
  ((ModuleCat.restrictScalars ρ).mapIso
    ((Stacks.DerivedIndexing.rightDerivedIso
      (_root_.SheafOfModules.evaluation.{u} (ringSheaf O) (op ⊤)) q).app F)).toLinearEquiv

theorem formCone_exact (i : ℤ) : (toSC (coneSC O F i)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n =>
    (CochainComplex.mappingCone.triangleRotateShortComplexSplitting
      (𝟙 (singlePlus O F (i + 1)).obj) n).shortExact

theorem formCone_zero (i n : ℤ) : IsZero (hypercohomology O (coneSC O F i).X₂ n) :=
  isZero_hypercohomology_of_homotopy O (coneSC O F i).X₂
    (CochainComplex.mappingCone.homotopyToZeroOfId (singlePlus O F (i + 1)).obj) n

theorem formCone_bijective (i n : ℤ) :
    Function.Bijective (boundaryK O ρ (coneSC O F i) (formCone_exact O F i) n (n + 1) rfl) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    exact fun x hx => boundary_injective O (coneSC O F i) (formCone_exact O F i)
      (formCone_zero O F i) n x hx
  · intro y
    letI := ModuleCat.subsingleton_of_isZero (formCone_zero O F i (n + 1))
    exact hypercohomology_exact₁ O (coneSC O F i) (formCone_exact O F i) n y
      (Subsingleton.elim _ _)

def formColumnStep (i n : ℤ) :
    hypercohomologyK O ρ (singlePlus O F i) n ≃ₗ[L]
      hypercohomologyK O ρ (singlePlus O F (i + 1)) (n + 1) := by
  let e : (coneSC O F i).X₃ ≅ singlePlus O F i := ObjectProperty.isoMk _
    (((CochainComplex.singleFunctors (_root_.SheafOfModules.{u} (ringSheaf O))).shiftIso
      1 i (i + 1) (by omega)).app F)
  exact ((ModuleCat.restrictScalars ρ).mapIso
      (hypercohomologyMapIso O e.symm n)).toLinearEquiv.trans
    (LinearEquiv.ofBijective _ (formCone_bijective O ρ F i n))

/-- Shifting a single sheaf and the index by the same nonnegative
integer preserves ordinary cohomology, including its scalar action. -/
theorem sectionsH_shift (q i : ℕ) :
    Nonempty (sectionsH O ρ F q ≃ₗ[L]
      hypercohomologyK O ρ (singlePlus O F i) ((q : ℤ) + i)) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact ⟨sectionsH_single O ρ F q⟩
  | succ i ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact ⟨ih.some.trans (formColumnStep O ρ F i ((q : ℤ) + i))⟩

theorem sectionsH_column (A : Resolution O) (i q : ℕ) (e : F ≅ A.obj.X i) :
    Nonempty (sectionsH O ρ F q ≃ₗ[L] gradedGroups O ρ A i ((q : ℤ) + i)) := by
  let t := ((ModuleCat.restrictScalars ρ).mapIso
    (((_root_.SheafOfModules.evaluation.{u} (ringSheaf O) (op ⊤)).rightDerived q).mapIso e)
    ).toLinearEquiv
  exact ⟨t.trans (sectionsH_shift O ρ (A.obj.X i) q i).some⟩

end QHD.StacksBridge.HodgeComparison
