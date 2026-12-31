import QHD.StacksBridge.CompactGluing
import Mathlib.Topology.Compactness.Paracompact

/-! # Representatives of singular cochain germs on an open subset

An open subset of the compact surface need not be compact. Work in the
subspace, shrink a locally finite refinement to a closed cover, and use
the ambient singular simplices to construct a single global cochain.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace

variable {V : TopCat.{0}} {L : Type} [Field L] [CharZero L]

/-- Around a given point, discard every closed member of a locally
finite family that misses the point. The resulting neighbourhood is
open in the ambient space. -/
theorem avoid_inactive (O : Opens V) {ι : Type} (D : ι → Set O)
    (lf : LocallyFinite D) (closed : ∀ j, IsClosed (D j)) (x : O) :
    ∃ B : Opens V, x.val ∈ B ∧ ∀ y ∈ B, ∃ z : O, z.val = y ∧
      ∀ j, z ∈ D j → x ∈ D j := by
  classical
  let bad (j : ι) : Set O := if x ∈ D j then ∅ else D j
  have lf' : LocallyFinite bad := lf.subset (fun j => by
    by_cases h : x ∈ D j <;> simp [bad, h])
  have hc : IsClosed (⋃ j, bad j) := lf'.isClosed_iUnion (fun j => by
    by_cases h : x ∈ D j
    · simpa only [bad, if_pos h] using (isClosed_empty : IsClosed (∅ : Set O))
    · simpa only [bad, if_neg h] using closed j)
  let B : Opens V := ⟨Subtype.val '' (⋃ j, bad j)ᶜ, O.isOpen.isOpenMap_subtypeVal _
    hc.isOpen_compl⟩
  have hx : x ∉ ⋃ j, bad j := by
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    by_cases hx : x ∈ D j <;> simp [bad, hx] at hj
  refine ⟨B, ⟨x, hx, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, rfl, ?_⟩
  intro j hj
  by_contra h
  exact hz (Set.mem_iUnion.mpr ⟨j, by simpa only [bad, if_neg h] using hj⟩)

/-- One neighbourhood works for all indices that can be chosen by the
simplex tags there. Only finitely many indices occur at the centre. -/
theorem locally_finite_agreement (O : Opens V) {ι : Type} (D : ι → Set O)
    (lf : LocallyFinite D) (closed : ∀ j, IsClosed (D j)) (i : ℤ)
    (a : ι → (chains V).X i →ₗ[ℚ] L) (t : (chains V).X i →ₗ[ℚ] L) (x : O)
    (localEq : ∀ j, x ∈ D j → ∃ U : Opens V, x.val ∈ U ∧ AgreesOn i U (a j) t) :
    ∃ W : Opens V, x.val ∈ W ∧ ∀ y ∈ W, ∃ z : O, z.val = y ∧
      ∀ j, z ∈ D j → AgreesOn i W (a j) t := by
  classical
  let I := {j | x ∈ D j}
  letI : Fintype I := (lf.point_finite x).fintype
  choose U hx hu using (fun j : I => localEq j.val j.property)
  let A : Opens V := ⟨⋂ j : I, (U j : Set V), isOpen_iInter_of_finite (fun j => (U j).isOpen)⟩
  have sub (j : I) : A ≤ U j := Set.iInter_subset (fun j : I => (U j : Set V)) j
  obtain ⟨B, hb, good⟩ := avoid_inactive O D lf closed x
  refine ⟨A ⊓ B, ⟨Set.mem_iInter.mpr hx, hb⟩, ?_⟩
  intro y hy
  obtain ⟨z, hz, h⟩ := good y hy.2
  refine ⟨z, hz, ?_⟩
  intro j hj
  let k : I := ⟨j, h j hj⟩
  exact agree_shrink (hu k) (le_trans inf_le_left (sub k))

/-- The prescribed germs on O have a representative on all of V. -/
theorem open_representative [T2Space V] (O : Opens V) [ParacompactSpace O] (i : ℤ)
    (P : O → ((chains V).X i →ₗ[ℚ] L) → Prop)
    (loc : ∀ x : O, ∃ (a : (chains V).X i →ₗ[ℚ] L) (U : Opens V),
      x.val ∈ U ∧ ∀ y : O, y.val ∈ U → P y a)
    (agree : ∀ x a b, P x a → P x b → ∃ U : Opens V, x.val ∈ U ∧ AgreesOn i U a b)
    (transfer : ∀ x a b, P x b → (∃ U : Opens V, x.val ∈ U ∧ AgreesOn i U a b) → P x a) :
    ∃ a : (chains V).X i →ₗ[ℚ] L, ∀ x, P x a := by
  classical
  choose a U hx ha using loc
  let G (j : O) : Set O := Subtype.val ⁻¹' (U j : Set V)
  have cov : (⋃ j, G j) = Set.univ :=
    Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  obtain ⟨B, hB, hcov, lf, hb⟩ := precise_refinement G
    (fun j => (U j).isOpen.preimage continuous_subtype_val) cov
  obtain ⟨D, cover, closed, sub⟩ := exists_iUnion_eq_closed_subset hB lf.point_finite hcov
  have activeAt (x : O) : ∃ j, x ∈ D j :=
    Set.mem_iUnion.mp (by rw [cover]; exact Set.mem_univ x)
  choose active hactive using activeAt
  let tag (y : V) : (chains V).X i →ₗ[ℚ] L :=
    if h : y ∈ O then a (active ⟨y, h⟩) else 0
  obtain ⟨b, hb'⟩ := choose_on_chains i tag
  refine ⟨b, ?_⟩
  intro x
  have h := ha x x (hx x)
  obtain ⟨W, hw, hW⟩ := locally_finite_agreement O D (lf.subset sub) closed i a (a x) x
    (fun j hj => agree x _ _ (ha j x (hb j (sub j hj))) h)
  refine transfer x b (a x) h ⟨W, hw, hb' W (a x) ?_⟩
  intro y hy
  obtain ⟨z, rfl, hz⟩ := hW y hy
  change AgreesOn i W (if h : z.val ∈ O then a (active ⟨z.val, h⟩) else 0) (a x)
  rw [dif_pos z.property]
  exact hz (active z) (hactive z)

end QHD.StacksBridge.HodgeComparison
