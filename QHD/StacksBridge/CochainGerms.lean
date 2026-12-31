import QHD.StacksBridge.CompactGluing
import QHD.StacksBridge.LocalResolutions

/-! # The global map to germs from the local definition of sheafification -/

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

variable {V : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0})
  {L : Type} [Field L] [CharZero L] (ρ : L →+* SectionRing (ringSheaf R) ⊤)
  (S : Resolution R)

abbrev underlying (i : ℤ) : V.Presheaf AddCommGrpCat.{0} :=
  (S.obj.X i).val.presheaf

abbrev sectionGerm (i : ℤ) (x : V) (a : (sectionsL R ρ S).X i) :
    (underlying R S i).stalk x :=
  (underlying R S i).germ ⊤ x trivial a

theorem sectionGerm_ext (i : ℤ) (a b : (sectionsL R ρ S).X i)
    (h : ∀ x, sectionGerm R ρ S i x a = sectionGerm R ρ S i x b) : a = b := by
  let F : TopCat.Sheaf AddCommGrpCat.{0} V := ⟨underlying R S i, (S.obj.X i).isSheaf⟩
  exact TopCat.Presheaf.section_ext F ⊤ a b (fun x _ => h x)

theorem sectionGerm_neighbourhood (i : ℤ) (a b : (sectionsL R ρ S).X i) (x : V)
    (h : sectionGerm R ρ S i x a = sectionGerm R ρ S i x b) :
    ∃ U : Opens V, x ∈ U ∧ ∀ y ∈ U, sectionGerm R ρ S i y a = sectionGerm R ρ S i y b := by
  let P := underlying R S i
  obtain ⟨U, hx, j, k, hab⟩ :=
    P.germ_eq (U := ⊤) (V := ⊤) x trivial trivial a b h
  exact ⟨U, hx, fun y hy => P.germ_ext U hy j k hab⟩

variable (π : cochains L V ⟶ sectionsL R ρ S)

/-- The map realizes germs if every stalk element has a cochain
representative, with equality detected by agreement near the point. -/
def RepresentsGerms : Prop :=
  ∀ (i : ℤ) (x : V),
    (∀ t : (underlying R S i).stalk x,
      ∃ a : (chains V).X i →ₗ[ℚ] L, sectionGerm R ρ S i x (π.f i a) = t) ∧
    ∀ a b : (chains V).X i →ₗ[ℚ] L,
      sectionGerm R ρ S i x (π.f i a) = sectionGerm R ρ S i x (π.f i b) ↔
        ∃ U : Opens V, x ∈ U ∧ AgreesOn i U a b

theorem germs_onto [CompactSpace V] [T2Space V] (hg : RepresentsGerms R ρ S π)
    (i : ℤ) : Function.Surjective (π.f i) := by
  intro t
  let P (x : V) (a : (chains V).X i →ₗ[ℚ] L) :=
    sectionGerm R ρ S i x (π.f i a) = sectionGerm R ρ S i x t
  have h (x : V) : ∃ (a : (chains V).X i →ₗ[ℚ] L) (U : Opens V), x ∈ U ∧ ∀ y ∈ U, P y a := by
    obtain ⟨a, ha⟩ := (hg i x).1 (sectionGerm R ρ S i x t)
    exact ⟨a, sectionGerm_neighbourhood R ρ S i (π.f i a) t x ha⟩
  obtain ⟨a, ha⟩ := compact_representative i P h
    (fun x a b ha hb => ((hg i x).2 a b).mp (Eq.trans ha (Eq.symm hb)))
    (fun x a b hb hab => (((hg i x).2 a b).mpr hab).trans hb)
  exact ⟨a, sectionGerm_ext R ρ S i _ _ ha⟩

theorem germ_kernel (hg : RepresentsGerms R ρ S π) : GermKernel V π := by
  intro i φ
  have hz : π.f i (0 : (chains V).X i →ₗ[ℚ] L) = 0 := map_zero (π.f i).hom
  constructor
  · intro h
    have loc (x : V) : ∃ U : Opens V, x ∈ U ∧ AgreesOn i U φ 0 :=
      ((hg i x).2 φ 0).mp (congrArg (sectionGerm R ρ S i x) (h.trans hz.symm))
    choose U hx hu using loc
    refine ⟨U, hx, iSup_le ?_⟩
    intro x z hz'
    obtain ⟨w, rfl⟩ := hz'
    exact hu x w
  · rintro ⟨U, hx, hu⟩
    refine Eq.trans (sectionGerm_ext R ρ S i _ _ ?_) hz
    intro x
    refine ((hg i x).2 φ 0).mpr ⟨U x, hx x, ?_⟩
    have h : LinearMap.range (includedChains V (U x) i).hom ≤ LinearMap.ker φ :=
      le_trans (le_iSup (fun y => LinearMap.range (includedChains V (U y) i).hom) x) hu
    exact fun z => h ⟨z, rfl⟩

end QHD.StacksBridge.HodgeComparison
