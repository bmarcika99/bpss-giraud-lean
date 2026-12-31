import QHD.StacksBridge.GiraudSubdivision
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # Restriction and extension of singular cochains

Work with the rational chains used for the relative groups in the BPSS
comparison. Extension across an inclusion is only used degree by degree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace Opposite

open QHD.Deformation.RationalHomology
open scoped Simplicial

abbrev SCo (L : Type) [Field L] [CharZero L] (V : TopCat.{0}) (i : ℤ) :=
  (chains V).X i →ₗ[ℚ] L

variable {V W Z : TopCat.{0}} {L : Type} [Field L] [CharZero L] {i : ℤ}

abbrev chainPush (f : V ⟶ W) : chains V ⟶ chains W :=
  HomologicalComplex.extendMap (singularQ.map f) ComplexShape.embeddingUpNat.op

abbrev pullC (f : V ⟶ W) (i : ℤ) (a : SCo L W i) : SCo L V i :=
  a.comp ((chainPush f).f i).hom

abbrev cob (a : SCo L V i) (j : ℤ) : SCo L V j :=
  a.comp ((chains V).d j i).hom

theorem pullC_id (a : SCo L V i) : pullC (𝟙 V) i a = a := by
  unfold pullC chainPush
  have hmap : singularQ.map (𝟙 V) = 𝟙 (singularQ.obj V) := by
    simp
  rw [hmap, HomologicalComplex.extendMap_id]
  rfl

theorem pullC_comp (f : V ⟶ W) (g : W ⟶ Z) (a : SCo L Z i) :
    pullC (f ≫ g) i a = pullC f i (pullC g i a) := by
  unfold pullC chainPush
  rw [Functor.map_comp, HomologicalComplex.extendMap_comp] <;> rfl

theorem pullC_cob (f : V ⟶ W) (a : SCo L W i) (j : ℤ) :
    pullC f j (cob a j) = cob (pullC f i a) j := by
  apply LinearMap.ext
  intro z
  exact congrArg (fun g : (chains V).X j ⟶ (chains W).X i => a (g z))
    ((chainPush f).comm j i)

theorem negative_chains (V : TopCat.{0}) (hi : i < 0) : Subsingleton ((chains V).X i) :=
  ModuleCat.subsingleton_of_isZero
    ((singularQ.obj V).isZero_extend_X ComplexShape.embeddingUpNat.op i
      (fun n => show (n : ℤ) ≠ i by omega))

theorem negative_cochain (hi : i < 0) (a : SCo L V i) : a = 0 := by
  letI := negative_chains V hi
  apply LinearMap.ext
  intro z
  rw [Subsingleton.elim z 0]
  exact map_zero a

theorem chainPush_injective (f : V ⟶ W) [Mono f] (i : ℤ) :
    Function.Injective ((chainPush f).f i) := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have hn : ComplexShape.embeddingUpNat.op.f n = (n : ℤ) := rfl
    unfold chainPush
    rw [HomologicalComplex.extendMap_f _ _ hn]
    letI : Mono ((singularQ.map f).f n) := inferInstanceAs
      (Mono ((HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).map
        (singularQ.map f)))
    exact (ModuleCat.mono_iff_injective _).mp inferInstance
  · letI := negative_chains V (show i < 0 by omega)
    exact fun _ _ _ => Subsingleton.elim _ _

theorem pullC_onto (f : V ⟶ W) [Mono f] (a : SCo L V i) :
    ∃ b : SCo L W i, pullC f i b = a := by
  apply through_range L ((chainPush f).f i).hom a
  have e : LinearMap.ker ((chainPush f).f i).hom = ⊥ :=
    LinearMap.ker_eq_bot.mpr (chainPush_injective f i)
  exact e.le.trans bot_le

abbrev openSpace (V : TopCat.{0}) (U : Opens V) := (Opens.toTopCat V).obj U

abbrev openInc {U D : Opens V} (j : D ⟶ U) : openSpace V D ⟶ openSpace V U :=
  (Opens.toTopCat V).map j

theorem restrict_ambient {U D : Opens V} (j : D ⟶ U) (a : SCo L V i) :
    pullC (openInc j) i (pullC U.inclusion' i a) = pullC D.inclusion' i a :=
  (pullC_comp (openInc j) U.inclusion' a).symm

/-- Only the inclusion into the original open needs to be null-homotopic. -/
theorem local_null (hlc : LocallyContractibleSpace V) {x : V} {U : Opens V}
    (hx : x ∈ U) :
    ∃ (D : Opens V) (j : D ⟶ U), x ∈ D ∧ (openInc j).hom.Nullhomotopic := by
  obtain ⟨B, hBU, hB, hnull⟩ := hlc x U (U.isOpen.mem_nhds hx)
  obtain ⟨D, hDB, ho, hxD⟩ := mem_nhds_iff.mp hB
  let E : Opens V := ⟨D, ho⟩
  have hEU : E ≤ U := hDB.trans hBU
  exact ⟨E, homOfLE hEU, hxD, hnull.comp_left (ContinuousMap.inclusion hDB)⟩

end QHD.StacksBridge.HodgeComparison
