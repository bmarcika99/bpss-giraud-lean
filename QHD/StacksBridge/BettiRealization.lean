import QHD.StacksBridge.CochainFlasque
import QHD.StacksBridge.GiraudSubdivision

/-! # The constant sheaf and rational Betti numbers

Use the flasque complex of germs of singular cochains. All cochain
comparisons here take place before passing to cohomology.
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

open QHD.Deformation.RationalHomology

section Singular

variable {W : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology W) CommRingCat.{0})
  {E : Type} [Field E] [CharZero E] (σ : E →+* SectionRing (ringSheaf R) ⊤)

/-- Local data for the sheaves of singular cochains. The projection is
from global cochains to global sections of the complex of germs. -/
def SingularResolution : Prop :=
  CompactSpace W ∧ T2Space W ∧
  ∃ (S : Resolution R) (η : coefficients R ⟶ S) (π : cochains E W ⟶ sectionsL R σ S),
    LocallyIso R η ∧ (∀ i : ℤ, (abSheaf (S.obj.X i)).IsFlasque) ∧
    RepresentsGerms R σ S π

/-- On a second-countable compact Hausdorff space, it suffices to check
the augmentation and the cochain presentation on stalks. -/
theorem singularResolution_of_germs [CompactSpace W] [T2Space W] [SecondCountableTopology W]
    (S : Resolution R) (η : coefficients R ⟶ S) (π : cochains E W ⟶ sectionsL R σ S)
    (hη : LocallyIso R η) (germs : RepresentsGerms R σ S π) :
    SingularResolution R σ :=
  ⟨inferInstance, inferInstance, S, η, π, hη,
    germs_flasque_of_secondCountable R σ S π germs, germs⟩

theorem betti_comparison (hs : SingularResolution R σ)
    (A : Resolution R) (α : coefficients R ⟶ A) (ha : LocallyIso R α) (n : ℤ) :
    Nonempty (hypercohomologyK R σ A n ≃ₗ[E] (cochains E W).homology n) := by
  obtain ⟨cmp, sep, S, η, π, hη, fl, germs⟩ := hs
  letI := cmp
  letI := sep
  have onto := germs_onto R σ S π germs
  have germ := germ_kernel R σ S π germs
  exact ⟨(resolutionEquiv R σ α η ha hη fl n).trans
    (germEquiv W (subdivision W) π onto germ n).symm⟩

theorem betti_euler (hs : SingularResolution R σ)
    (A : Resolution R) (α : coefficients R ⟶ A) (ha : LocallyIso R α)
    (hb : BoundedFour (hypercohomologyK R σ A)) :
    FiniteHomology W ∧ (∀ n : ℕ, 4 < n → Subsingleton (H W n)) ∧
    euler (hypercohomologyK R σ A) = euler4 W := by
  have cmp := betti_comparison R σ hs A α ha
  have rank (n : ℕ) : FiniteDimensional ℚ (H W n) ∧
      dimAt (hypercohomologyK R σ A) n = betti W n := by
    obtain ⟨e⟩ := cmp n
    letI := hb.1 n
    have h := singular_rank E W n (Module.Finite.equiv e)
    exact ⟨h.1, (congrArg Int.ofNat e.finrank_eq).trans h.2⟩
  refine ⟨fun n => (rank n).1, ?_, euler_of_ranks W _ (fun n _ => (rank n).2)⟩
  intro n hn
  letI := (rank n).1
  letI := hb.1 n
  have z : betti W n = 0 := (rank n).2.symm.trans
    (congrArg Int.ofNat (Module.finrank_zero_iff.mpr (hb.2 n (.inr (by omega)))))
  have hr : Module.finrank ℚ (H W n) = 0 := by
    unfold betti at z
    exact_mod_cast z
  exact Module.finrank_zero_iff.mp hr

end Singular

end QHD.StacksBridge.HodgeComparison
