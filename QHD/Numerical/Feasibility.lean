import QHD.Numerical.Giraud

/-! Existence of a feasible integral bound using only finite-dimensional
linear algebra and rounding. This discharges the bound hypothesis in
`giraud_exists_of_bound`. -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Intersection

def rowLinear (M : Intersection ι) : RCycle ι →ₗ[ℚ] RCycle ι where
  toFun x := M.row x
  map_add' x y := by
    funext i
    exact M.row_add x y i
  map_smul' c x := by
    funext i
    change (∑ j, (M.entry i j : ℚ) * (c * x j)) =
      c * ∑ j, (M.entry i j : ℚ) * x j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem rowLinear_injective (M : Intersection ι) : Function.Injective M.rowLinear := by
  classical
  intro x y he
  have hz : ∀ i, M.row (x-y) i = 0 := by
    intro i
    have hi : M.row x i = M.row y i := congrFun he i
    rw [M.row_sub, hi, sub_self]
  by_contra hn
  have hh := M.negDef (x-y) (sub_ne_zero.mpr hn)
  change (∑ i, (x-y) i * M.row (x-y) i) < 0 at hh
  simp [hz] at hh

theorem row_surjective (M : Intersection ι) : ∀ b : RCycle ι, ∃ x, M.row x = b := by
  classical
  intro b
  exact LinearMap.injective_iff_surjective.mp M.rowLinear_injective b

/-- The ceiling error is bounded strictly by one. -/
theorem ceil_error (a : ℚ) : 0 ≤ (Int.ceil a : ℚ) - a ∧ (Int.ceil a : ℚ) - a < 1 := by
  have h₁ : a ≤ (Int.ceil a : ℚ) := Int.le_ceil a
  have h₂ : (Int.ceil a - 1 : ℤ) < Int.ceil a := by omega
  have h₃ := (Int.lt_ceil (α := ℚ)).mp h₂
  push_cast at h₃
  exact ⟨by linarith, by linarith⟩

/-- Any coefficientwise rounding error in [0,1] has intersection bounded
above by the sum of absolute values of all matrix entries. -/
def roundingBound (M : Intersection ι) : ℚ := ∑ i, ∑ j, |(M.entry i j : ℚ)|

theorem rounding_row_le (M : Intersection ι) (e : RCycle ι)
    (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (i : ι) : M.row e i ≤ M.roundingBound := by
  have hr : M.row e i ≤ ∑ j, |(M.entry i j : ℚ)| := by
    unfold row
    apply Finset.sum_le_sum
    intro j _
    by_cases h : 0 ≤ (M.entry i j : ℚ)
    · rw [abs_of_nonneg h]
      simpa using mul_le_mul_of_nonneg_left (he j).2 h
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (he j).1).trans
        (abs_nonneg _)
  have hs : (∑ j, |(M.entry i j : ℚ)|) ≤ M.roundingBound := by
    unfold roundingBound
    exact Finset.single_le_sum
      (f := fun a : ι => ∑ j : ι, |(M.entry a j : ℚ)|)
      (fun a _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
      (Finset.mem_univ i)
  exact hr.trans hs

/-- Solve the rational intersection equations with a sufficiently negative
right-hand side, then round up. No integral inverse is required. -/
theorem feasible_bound_exists (M : Intersection ι) (b : RCycle ι) :
    ∃ w : ICycle ι, M.Feasible b w := by
  obtain ⟨v, hv⟩ := M.row_surjective (fun i => M.row b i - M.roundingBound - 1)
  let w := ceilCycle v
  let e := castCycle w - v
  have he : ∀ i, 0 ≤ e i ∧ e i ≤ 1 := by
    intro i
    change 0 ≤ (Int.ceil (v i) : ℚ) - v i ∧ (Int.ceil (v i) : ℚ) - v i ≤ 1
    exact ⟨(ceil_error (v i)).1, le_of_lt (ceil_error (v i)).2⟩
  refine ⟨w, ?_⟩
  intro i
  have h := M.rounding_row_le e he i
  have hvi : M.row v i = M.row b i - M.roundingBound - 1 := congrFun hv i
  have heq : castCycle w - b = e + (v - b) := by
    funext j
    change (w j : ℚ) - b j = ((w j : ℚ) - v j) + (v j - b j)
    ring
  have hd : M.row (v - b) i = -M.roundingBound - 1 := by
    rw [M.row_sub v b i, hvi]
    ring
  change M.row (castCycle w - b) i ≤ 0
  calc
    M.row (castCycle w - b) i = M.row e i + M.row (v - b) i :=
      (congrArg (fun x : RCycle ι => M.row x i) heq).trans
        (M.row_add e (v - b) i)
    _ ≤ 0 := by linarith only [h, hd]

/-- Existence and uniqueness of the Giraud cycle now requires no extra
mathematical assumptions beyond the finite negative definite matrix. -/
theorem giraud_exists (M : Intersection ι) (b : RCycle ι) :
    ∃ w, M.LeastFeasible b w ∧ UnitPath (M.Permitted b) (ceilCycle b) w := by
  obtain ⟨u, hu⟩ := M.feasible_bound_exists b
  exact M.giraud_exists_of_bound b u hu

end Intersection

#print axioms Intersection.row_surjective
#print axioms Intersection.feasible_bound_exists
#print axioms Intersection.giraud_exists

end QHD.Numerical
