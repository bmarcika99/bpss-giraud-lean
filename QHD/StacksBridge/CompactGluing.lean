import QHD.StacksBridge.SimplexGluing
import Mathlib.Topology.ShrinkingLemma

/-! # Global representatives of singular cochain germs

Shrink a finite open cover to a closed cover. At x only the closed
sets containing x matter, since all the others can be avoided on a
single neighbourhood. This gives a neighbourhood on which the cochain
chosen simplex by simplex has the prescribed germ.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace QHD.Deformation.RationalHomology
open scoped Simplicial

variable {V : TopCat.{0}} {L : Type} [Field L] [CharZero L]

theorem finite_shrinking [CompactSpace V] [T2Space V]
    (U : V → Opens V) (hu : ∀ x, x ∈ U x) :
    ∃ (s : Finset V) (D : s → Set V),
      (∀ j, IsClosed (D j)) ∧ (∀ j, D j ⊆ U j.val) ∧ ∀ x : V, ∃ j, x ∈ D j := by
  classical
  have cov : Set.univ ⊆ ⋃ x : V, (U x : Set V) :=
    fun x _ => Set.mem_iUnion.mpr ⟨x, hu x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set V))
    (fun x => (U x).isOpen) cov
  have h : (⋃ j : s, (U j.val : Set V)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨hi', hx⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i, hi'⟩, hx⟩
  obtain ⟨D, cover, closed, sub⟩ := exists_iUnion_eq_closed_subset
    (u := fun j : s => (U j.val : Set V)) (fun j => (U j.val).isOpen)
    (fun _ => Set.toFinite _) h
  exact ⟨s, D, closed, sub, fun x => Set.mem_iUnion.mp (by rw [cover]; exact Set.mem_univ x)⟩

theorem finite_agreement {ι : Type} [Finite ι] (D : ι → Set V)
    (hd : ∀ j, IsClosed (D j)) (i : ℤ)
    (a : ι → (chains V).X i →ₗ[ℚ] L) (t : (chains V).X i →ₗ[ℚ] L) (x : V)
    (localEq : ∀ j, x ∈ D j → ∃ U : Opens V, x ∈ U ∧ AgreesOn i U (a j) t) :
    ∃ U : Opens V, x ∈ U ∧ ∀ j, ∀ y ∈ U, y ∈ D j → AgreesOn i U (a j) t := by
  classical
  have one (j : ι) : ∃ U : Opens V, x ∈ U ∧
      ∀ y ∈ U, y ∈ D j → AgreesOn i U (a j) t := by
    by_cases h : x ∈ D j
    · obtain ⟨U, hx, hu⟩ := localEq j h
      exact ⟨U, hx, fun _ _ _ => hu⟩
    · exact ⟨⟨(D j)ᶜ, (hd j).isOpen_compl⟩, h, fun _ hy hy' => (hy hy').elim⟩
  choose U hx hu using one
  let W : Opens V := ⟨⋂ j, (U j : Set V), isOpen_iInter_of_finite (fun j => (U j).isOpen)⟩
  have sub (j : ι) : W ≤ U j := Set.iInter_subset (fun j => (U j : Set V)) j
  refine ⟨W, Set.mem_iInter.mpr hx, ?_⟩
  intro j y hy hy'
  exact agree_shrink (hu j y (sub j hy) hy') (sub j)

theorem compact_representative [CompactSpace V] [T2Space V] (i : ℤ)
    (P : V → ((chains V).X i →ₗ[ℚ] L) → Prop)
    (loc : ∀ x : V, ∃ (a : (chains V).X i →ₗ[ℚ] L) (U : Opens V),
      x ∈ U ∧ ∀ y ∈ U, P y a)
    (agree : ∀ x a b, P x a → P x b → ∃ U : Opens V, x ∈ U ∧ AgreesOn i U a b)
    (transfer : ∀ x a b, P x b → (∃ U : Opens V, x ∈ U ∧ AgreesOn i U a b) → P x a) :
    ∃ a : (chains V).X i →ₗ[ℚ] L, ∀ x, P x a := by
  classical
  choose a U hx ha using loc
  obtain ⟨s, D, closed, sub, cover⟩ := finite_shrinking U hx
  choose active hactive using cover
  obtain ⟨b, hb⟩ := choose_on_chains i (fun y => a (active y).val)
  refine ⟨b, ?_⟩
  intro x
  have h := ha x x (hx x)
  obtain ⟨W, hw, hW⟩ := finite_agreement D closed i (fun j => a j.val) (a x) x
    (fun j hj => agree x _ _ (ha j.val x (sub j hj)) h)
  exact transfer x b (a x) h ⟨W, hw, hb W (a x) (fun y hy => hW (active y) y hy (hactive y))⟩

end QHD.StacksBridge.HodgeComparison
