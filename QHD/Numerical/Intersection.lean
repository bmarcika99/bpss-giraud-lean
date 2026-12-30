import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic

/-! Numerical intersection theory, independent of geometry. The matrix is
integral; its quadratic form is tested over Q. We use entry i j = E_i E_j.
No assumption about a chosen enumeration of the vertices is necessary. -/

namespace QHD.Numerical

abbrev ICycle (ι : Type*) := ι → ℤ
abbrev RCycle (ι : Type*) := ι → ℚ

def castCycle {ι : Type*} (x : ICycle ι) : RCycle ι := fun i => x i

@[simp] theorem castCycle_apply {ι : Type*} (x : ICycle ι) (i : ι) :
    castCycle x i = (x i : ℚ) := rfl

structure Intersection (ι : Type*) [Fintype ι] where
  entry : ι → ι → ℤ
  symm : ∀ i j, entry i j = entry j i
  offdiag : ∀ i j, i ≠ j → 0 ≤ entry i j
  negDef : ∀ x : RCycle ι, x ≠ 0 →
    (∑ i, x i * (∑ j, (entry i j : ℚ) * x j)) < 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Intersection

def row (M : Intersection ι) (x : RCycle ι) (i : ι) : ℚ :=
  ∑ j, (M.entry i j : ℚ) * x j

def irow (M : Intersection ι) (x : ICycle ι) (i : ι) : ℤ :=
  ∑ j, M.entry i j * x j

@[simp] theorem row_cast (M : Intersection ι) (x : ICycle ι) (i : ι) :
    M.row (castCycle x) i = (M.irow x i : ℚ) := by
  simp [row, irow, Int.cast_sum, Int.cast_mul]

@[simp] theorem row_add (M : Intersection ι) (x y : RCycle ι) (i : ι) :
    M.row (x + y) i = M.row x i + M.row y i := by
  simp [row, mul_add, Finset.sum_add_distrib]

@[simp] theorem row_sub (M : Intersection ι) (x y : RCycle ι) (i : ι) :
    M.row (x - y) i = M.row x i - M.row y i := by
  simp [row, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem row_neg (M : Intersection ι) (x : RCycle ι) (i : ι) :
    M.row (-x) i = -M.row x i := by
  simp [row, Finset.sum_neg_distrib]

@[simp] theorem row_zero (M : Intersection ι) (i : ι) : M.row 0 i = 0 := by
  simp [row]

/-- At a coordinate where two cycles agree, the diagonal term cancels. -/
theorem row_le_of_eq (M : Intersection ι) {x y : RCycle ι} {i : ι}
    (hxy : ∀ j, x j ≤ y j) (hi : x i = y i) : M.row x i ≤ M.row y i := by
  unfold row
  apply Finset.sum_le_sum
  intro j hj
  by_cases h : i = j
  · subst j
    rw [hi]
  · apply mul_le_mul_of_nonneg_left (hxy j)
    exact_mod_cast M.offdiag i j h

/-- Positive part, taken coefficientwise. -/
def positivePart (x : RCycle ι) : RCycle ι := fun i => max (x i) 0

/-- The positive-part lemma used repeatedly in BPSS §§2–3. -/
theorem exists_positive_negative_row (M : Intersection ι) (x : RCycle ι)
    (hx : ∃ i, 0 < x i) : ∃ i, 0 < x i ∧ M.row x i < 0 := by
  classical
  by_contra h
  have hz : positivePart x ≠ 0 := by
    obtain ⟨i, hi⟩ := hx
    intro he
    have hh := congrFun he i
    change max (x i) 0 = 0 at hh
    rw [max_eq_left (le_of_lt hi)] at hh
    exact (ne_of_gt hi) hh
  have hnonneg : 0 ≤ ∑ i, positivePart x i * M.row (positivePart x) i := by
    apply Finset.sum_nonneg
    intro i hi
    by_cases hp : 0 < x i
    · have hrow : 0 ≤ M.row x i := by
        by_contra hn
        exact h ⟨i, hp, lt_of_not_ge hn⟩
      have hcmp : M.row x i ≤ M.row (positivePart x) i :=
        M.row_le_of_eq (fun j => le_max_left _ _) (by
          simp [positivePart, max_eq_left (le_of_lt hp)])
      exact mul_nonneg (le_max_right _ _) (hrow.trans hcmp)
    · have he : positivePart x i = 0 := max_eq_right (le_of_not_gt hp)
      simp [he]
  exact (not_lt_of_ge hnonneg) (M.negDef (positivePart x) hz)

/-- Maximum principle for the rational Lipman cone. -/
theorem cone_nonneg (M : Intersection ι) (x : RCycle ι)
    (hx : ∀ i, M.row x i ≤ 0) : ∀ i, 0 ≤ x i := by
  intro i
  by_contra h
  have hp : ∃ j, 0 < (-x) j := ⟨i, by
    change 0 < -x i
    linarith⟩
  obtain ⟨j, hj, hjrow⟩ := M.exists_positive_negative_row (-x) hp
  rw [row_neg] at hjrow
  linarith [hx j]

/-- Graph connectivity expressed as the positive off-diagonal cut property.
For a finite connected simple graph this follows by following a path across
any nonempty proper cut. The graph-to-matrix bridge is a separate task. -/
def CutConnected (M : Intersection ι) : Prop :=
  ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ →
    ∃ i ∈ s, ∃ j ∉ s, 0 < M.entry i j

/-- A positive neighbor of a zero coefficient forces positive intersection. -/
theorem row_pos_at_zero (M : Intersection ι) (x : RCycle ι) {i j : ι}
    (hx : ∀ a, 0 ≤ x a) (hi : x i = 0) (hj : 0 < x j)
    (hij : 0 < M.entry i j) : 0 < M.row x i := by
  have hne : i ≠ j := by
    intro h
    subst j
    rw [hi] at hj
    exact (lt_irrefl 0) hj
  have ht : ∀ a : ι, 0 ≤ (M.entry i a : ℚ) * x a := by
    intro a
    by_cases he : i = a
    · subst a
      simp [hi]
    · exact mul_nonneg (by exact_mod_cast M.offdiag i a he) (hx a)
  have hjpos : 0 < (M.entry i j : ℚ) * x j :=
    mul_pos (by exact_mod_cast hij) hj
  have hsum : (M.entry i j : ℚ) * x j ≤ M.row x i := by
    unfold row
    exact Finset.single_le_sum (fun a _ => ht a) (Finset.mem_univ j)
  exact hjpos.trans_le hsum

/-- A nonzero antinef cycle has strictly positive coefficients on a connected
intersection graph. -/
theorem cone_strict (M : Intersection ι) (hc : M.CutConnected) (x : RCycle ι)
    (hx : ∀ i, M.row x i ≤ 0) (hne : x ≠ 0) : ∀ i, 0 < x i := by
  classical
  have hn := M.cone_nonneg x hx
  intro a
  by_contra ha
  have hzero : x a = 0 := le_antisymm (le_of_not_gt ha) (hn a)
  let s : Finset ι := Finset.univ.filter (fun i => x i = 0)
  have hs : s.Nonempty := ⟨a, by simp [s, hzero]⟩
  have hproper : s ≠ Finset.univ := by
    intro he
    apply hne
    funext j
    have hm : j ∈ s := by rw [he]; exact Finset.mem_univ j
    simpa [s] using hm
  obtain ⟨i, hi, j, hj, hij⟩ := hc s hs hproper
  have hi0 : x i = 0 := by simpa [s] using hi
  have hj0 : x j ≠ 0 := by simpa [s] using hj
  have hjp : 0 < x j := lt_of_le_of_ne (hn j) (Ne.symm hj0)
  exact (not_lt_of_ge (hx i)) (M.row_pos_at_zero x hn hi0 hjp hij)

end Intersection

#print axioms Intersection.exists_positive_negative_row
#print axioms Intersection.cone_nonneg
#print axioms Intersection.cone_strict

end QHD.Numerical
