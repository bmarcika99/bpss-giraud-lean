import QHD.StacksBridge.FourDegreeEuler
import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.HypercohomologyBrutalDuality
import StacksFrontier.Topology.Sheaves.Cohomology.CechTotalComplex.HypercohomologyBrutalCollapse

/-! # The Euler characteristic of a three-term complex of sheaves

Use the long exact sequences for the stupid filtration. All differentials
are allowed. In particular no degeneration result is used.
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

open Stacks.Cohomology.RightDerivedBoundary (toSC)

variable {V : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology V) CommRingCat.{u})
  {K : Type u} [Field K] (ρ : K →+* SectionRing (ringSheaf O) ⊤)

abbrev Resolution := CochainComplex.Plus (_root_.SheafOfModules.{u} (ringSheaf O))

abbrev gradedGroups (A : Resolution O) (i : ℕ) :=
  hypercohomologyK O ρ (singlePlus O (A.obj.X i) i)

theorem exact_hyper (S : ShortComplex (Resolution O)) (h : (toSC S).ShortExact)
    (h₁ : BoundedFour (hypercohomologyK O ρ S.X₁))
    (h₃ : BoundedFour (hypercohomologyK O ρ S.X₃)) :
    BoundedFour (hypercohomologyK O ρ S.X₂) ∧
      euler (hypercohomologyK O ρ S.X₂) =
      euler (hypercohomologyK O ρ S.X₁) + euler (hypercohomologyK O ρ S.X₃) :=
  exact_four (A := hypercohomologyK O ρ S.X₁) (B := hypercohomologyK O ρ S.X₂)
    (C := hypercohomologyK O ρ S.X₃)
    (hypercohomologyMapK O ρ S.f) (hypercohomologyMapK O ρ S.g)
    (fun n => boundaryK O ρ S h n (n+1) rfl)
    (exact_f_g O S h) (fun n => exact_g_boundary O S h n (n+1) rfl)
    (fun n => exact_boundary_f O S h n (n+1) rfl) h₁ h₃

theorem three_terms (A : Resolution O) [A.obj.IsStrictlyGE 0]
    (ht : ∀ i : ℤ, 2 < i → IsZero (A.obj.X i))
    (hc : ∀ i : ℕ, i ≤ 2 → BoundedFour (gradedGroups O ρ A i)) :
    BoundedFour (hypercohomologyK O ρ A) ∧
      euler (hypercohomologyK O ρ A) =
      euler (gradedGroups O ρ A 0) + euler (gradedGroups O ρ A 1) +
        euler (gradedGroups O ρ A 2) := by
  let T (i : ℤ) := hypercohomologyK O ρ (truncPlus O A.obj i)
  have hz (n : ℤ) : Subsingleton (T 3 n) :=
    show Subsingleton (hypercohomology O (truncPlus O A.obj 3) n) from
      ModuleCat.subsingleton_of_isZero
        (isZero_hypercohomology_truncPlus_of_lt O A.obj ht (by decide : (2 : ℤ) < 3) n)
  have h₃ : BoundedFour (T 3) := by
    refine ⟨fun n => ?_, fun n _ => hz n⟩
    letI := hz n
    letI : Finite (T 3 n) := Finite.of_subsingleton
    infer_instance
  have ez : euler (T 3) = 0 := by
    have d (n : ℤ) : dimAt (T 3) n = 0 := by
      letI := h₃.1 n
      exact congrArg Int.ofNat (Module.finrank_zero_iff.mpr (hz n))
    simp only [euler, d, sub_zero, add_zero]
  have step (i : ℕ) (hi : i ≤ 2) (h : BoundedFour (T ((i : ℤ)+1))) :
      BoundedFour (T i) ∧ euler (T i) = euler (T ((i : ℤ)+1)) + euler (gradedGroups O ρ A i) :=
    exact_hyper O ρ (truncSC O A.obj i) (truncSC_shortExact O A.obj i) h (hc i hi)
  obtain ⟨h₂, e₂⟩ := step 2 (by decide) h₃
  obtain ⟨h₁, e₁⟩ := step 1 (by decide) h₂
  obtain ⟨h₀, e₀⟩ := step 0 (by decide) h₁
  change euler (T 2) = euler (T 3) + euler (gradedGroups O ρ A 2) at e₂
  change euler (T 1) = euler (T 2) + euler (gradedGroups O ρ A 1) at e₁
  change euler (T 0) = euler (T 1) + euler (gradedGroups O ρ A 0) at e₀
  have h := transport_four (A := T 0) (B := hypercohomologyK O ρ A) h₀
    (fun n => ((ModuleCat.restrictScalars ρ).mapIso
      (hypercohomologyMapIso O (truncPlusIso O A 0) n)).toLinearEquiv)
  refine ⟨h.1, ?_⟩
  rw [h.2, e₀, e₁, e₂, ez]
  ring

end QHD.StacksBridge.HodgeComparison
