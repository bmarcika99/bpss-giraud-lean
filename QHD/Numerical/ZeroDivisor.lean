import QHD.Numerical.Canonical

/-! A useful coefficientwise simplification of the BPSS zero-residue
divisor. The cycle immediately after the zero-residue phase is the least
nonnegative integer vector strictly above b, i.e. max(0, floor(b)+1).
After translating back from E', this yields D+ = max(E', floor(Z_K)). -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Intersection

theorem afterZero_eq_floor (b : RCycle ι) :
    afterZero b = fun i => max 0 (Int.floor (b i) + 1) := by
  classical
  let w : ICycle ι := fun i => max 0 (Int.floor (b i) + 1)
  have hw : 0 ≤ w := fun i => le_max_left _ _
  have hs : ∀ i, 0 < residue b w i := by
    intro i
    have hlt : Int.floor (b i) < Int.floor (b i) + 1 := by omega
    have hlt' := Int.floor_lt.mp hlt
    have hh : ((Int.floor (b i) + 1 : ℤ) : ℚ) ≤ (w i : ℚ) := by
      exact_mod_cast (le_max_right (0 : ℤ) (Int.floor (b i) + 1))
    unfold residue
    linarith
  have h₁ := afterZero_le_of_strict_bound hw hs
  have h₂ : w ≤ afterZero b := by
    intro i
    have hn : 0 ≤ afterZero b i := (cutoff_nonneg b i).trans (cutoff_le_afterZero b i)
    have hp := afterZero_residue_pos b i
    unfold residue at hp
    have hlt : Int.floor (b i) < afterZero b i :=
      Int.floor_lt.mpr (by linarith)
    have hstep : Int.floor (b i) + 1 ≤ afterZero b i := by omega
    change max (0 : ℤ) (Int.floor (b i) + 1) ≤ afterZero b i
    exact max_le hn hstep
  exact le_antisymm h₁ h₂

/-- Integer translation of the rational floor, derived from its order
characterization to avoid relying on a version-specific floor API. -/
theorem floor_shift_int (a : ℚ) (n : ℤ) :
    Int.floor (a - (n : ℚ)) = Int.floor a - n := by
  apply le_antisymm
  · have h := Int.floor_le (a - (n : ℚ))
    have hh : ((Int.floor (a - (n : ℚ)) + n : ℤ) : ℚ) ≤ a := by
      push_cast
      linarith
    have h' := Int.le_floor.mpr hh
    omega
  · apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le a]

/-- The actual divisor D+ is the coefficientwise maximum of E' and
floor(Z_K), whenever b = Z_K - E - E' with E reduced. This is purely
arithmetic and does not require the graph to be rational. -/
theorem zero_divisor_max_formula (z : RCycle ι) (e' : ICycle ι) :
    e' + afterZero (z - (fun _ => (1 : ℚ)) - castCycle e') =
      fun i => max (e' i) (Int.floor (z i)) := by
  rw [afterZero_eq_floor]
  funext i
  change e' i + max 0 (Int.floor (z i - 1 - (e' i : ℚ)) + 1) =
    max (e' i) (Int.floor (z i))
  have he : z i - 1 - (e' i : ℚ) = z i - ((1 + e' i : ℤ) : ℚ) := by
    push_cast
    ring
  rw [he, floor_shift_int]
  have hEq : Int.floor (z i) - (1 + e' i) + 1 = Int.floor (z i) - e' i := by omega
  rw [hEq]
  by_cases h : Int.floor (z i) ≤ e' i
  · rw [max_eq_left (show Int.floor (z i) - e' i ≤ 0 by omega), max_eq_left h]
    omega
  · have h' : e' i ≤ Int.floor (z i) := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right (show 0 ≤ Int.floor (z i) - e' i by omega), max_eq_right h']
    omega

end Intersection

#print axioms Intersection.afterZero_eq_floor
#print axioms Intersection.zero_divisor_max_formula

end QHD.Numerical
