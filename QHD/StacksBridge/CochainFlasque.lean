import QHD.StacksBridge.CochainGerms
import QHD.StacksBridge.OpenCochainGluing

/-! # Flasqueness of the complex of singular cochain germs

The extension uses the equality test on stalks and a locally finite
cover of the target open set. It works degree by degree and does not
use exactness of the augmentation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace Opposite
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing abSheaf)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

variable {V : TopCat.{0}} (R : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0})
  {L : Type} [Field L] [CharZero L] (ρ : L →+* SectionRing (ringSheaf R) ⊤)
  (S : Resolution R) (π : cochains L V ⟶ sectionsL R ρ S)

/-- Every section on the open set is locally represented there by the
same ambient cochain, even when the open set is noncompact. -/
theorem open_germs_represented [T2Space V] (hg : RepresentsGerms R ρ S π)
    (i : ℤ) (O : Opens V) [ParacompactSpace O] (t : (underlying R S i).obj (op O)) :
    ∃ a : (chains V).X i →ₗ[ℚ] L, ∀ (x : V) (hx : x ∈ O),
      sectionGerm R ρ S i x (π.f i a) = (underlying R S i).germ O x hx t := by
  let F := underlying R S i
  let P (x : O) (a : (chains V).X i →ₗ[ℚ] L) :=
    sectionGerm R ρ S i x.val (π.f i a) = F.germ O x.val x.property t
  have loc (x : O) : ∃ (a : (chains V).X i →ₗ[ℚ] L) (U : Opens V),
      x.val ∈ U ∧ ∀ y : O, y.val ∈ U → P y a := by
    obtain ⟨a, ha⟩ := (hg i x.val).1 (F.germ O x.val x.property t)
    obtain ⟨U, hx, j, k, hab⟩ :=
      F.germ_eq (U := ⊤) (V := O) x.val trivial x.property (π.f i a) t ha
    refine ⟨a, U, hx, ?_⟩
    intro y hy
    exact F.germ_ext U hy j k hab
  obtain ⟨a, ha⟩ := open_representative O i P loc
    (fun x a b ha hb => ((hg i x.val).2 a b).mp (Eq.trans ha (Eq.symm hb)))
    (fun x a b hb hab => (((hg i x.val).2 a b).mpr hab).trans hb)
  exact ⟨a, fun x hx => ha ⟨x, hx⟩⟩

theorem germs_flasque [T2Space V] (hp : ∀ O : Opens V, ParacompactSpace O)
    (hg : RepresentsGerms R ρ S π) (i : ℤ) : (abSheaf (S.obj.X i)).IsFlasque := by
  let F := underlying R S i
  let G : TopCat.Sheaf AddCommGrpCat.{0} V := ⟨F, (S.obj.X i).isSheaf⟩
  change TopCat.Presheaf.IsFlasque F
  constructor
  intro U W j
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro t
  let A := U.unop
  let B := W.unop
  letI : ParacompactSpace B := hp B
  obtain ⟨a, ha⟩ := open_germs_represented R ρ S π hg i B t
  let b : F.obj (op (⊤ : Opens V)) := π.f i a
  let l : A ⟶ ⊤ := homOfLE le_top
  refine ⟨F.map l.op b, ?_⟩
  apply TopCat.Presheaf.section_ext G B
  intro x hx
  have hA : x ∈ A := (leOfHom j.unop) hx
  exact (F.germ_res_apply' (U := B) (V := A) j x hx (F.map l.op b)).trans
    ((F.germ_res_apply l x hA b).trans (ha x hx))

theorem germs_flasque_of_secondCountable [CompactSpace V] [T2Space V]
    [SecondCountableTopology V] (hg : RepresentsGerms R ρ S π) (i : ℤ) :
    (abSheaf (S.obj.X i)).IsFlasque := by
  refine germs_flasque R ρ S π ?_ hg i
  intro O
  letI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  infer_instance

end QHD.StacksBridge.HodgeComparison
