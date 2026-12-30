import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Cast.Basic

/-! # Finite scalar avoidance from a characteristic bound

The geometric constructions avoid finitely many values. They therefore
need a bounded number of distinct scalars, rather than an infinite field.
-/

namespace QHD.GoodCharacteristic

variable {K : Type*} [Field K] {m n : ℕ}

def EnoughScalars (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ s : Finset K, s.card ≤ n → ∃ a : K, a ∉ s

theorem EnoughScalars.mono (h : EnoughScalars K n) (hmn : m ≤ n) :
    EnoughScalars K m := fun s hs => h s (hs.trans hmn)

theorem enoughScalars_of_infinite [Infinite K] (n : ℕ) : EnoughScalars K n := by
  intro s _
  exact Infinite.exists_notMem_finset s

/-- If the indicated factorial is invertible, the scalar values of
`0, ..., n` are distinct and cannot fit in a set of cardinality at most n. -/
theorem enoughScalars_of_factorial (h : ((n + 1).factorial : K) ≠ 0) :
    EnoughScalars K n := by
  classical
  have small (d : ℕ) (hd : 0 < d) (hdn : d ≤ n + 1) : (d : K) ≠ 0 := by
    obtain ⟨r,hr⟩ := Nat.dvd_factorial hd hdn
    intro hz
    apply h
    rw [hr, Nat.cast_mul, hz, zero_mul]
  have inj : Function.Injective (fun i : Fin (n + 1) => (i.val : K)) := by
    intro a b hab
    change (a.val : K) = (b.val : K) at hab
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply small (b.val - a.val) (Nat.sub_pos_of_lt hlt)
        ((Nat.sub_le _ _).trans (Nat.le_of_lt b.isLt))
      have he := congrArg (fun d : ℕ => (d : K))
        (Nat.sub_add_cancel (le_of_lt hlt))
      rw [Nat.cast_add, ← hab] at he
      exact add_right_cancel (he.trans (zero_add _).symm)
    · apply small (a.val - b.val) (Nat.sub_pos_of_lt hgt)
        ((Nat.sub_le _ _).trans (Nat.le_of_lt a.isLt))
      have he := congrArg (fun d : ℕ => (d : K))
        (Nat.sub_add_cancel (le_of_lt hgt))
      rw [Nat.cast_add, hab] at he
      exact add_right_cancel (he.trans (zero_add _).symm)
  intro s hs
  by_contra hnone
  have hall (a : K) : a ∈ s := by
    by_contra ha
    exact hnone ⟨a,ha⟩
  have sub : (Finset.univ.image (fun i : Fin (n + 1) => (i.val : K))) ⊆ s := by
    intro a _
    exact hall a
  have hcard := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact Nat.not_succ_le_self n (hcard.trans hs)

end QHD.GoodCharacteristic
