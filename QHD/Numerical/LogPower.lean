import QHD.Numerical.ResolutionWeights

/-! # Integral orders for the power of the logarithmic line

Negative definiteness fixes the rational cycle. A common multiple of
the denominators provides integral orders. The extra positive factor
allows a further tensor power. This numerical construction does not
assert existence of a geometric trivialization. -/

noncomputable section

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Intersection ι)

def canonicalCycle : RCycle ι := Classical.choose M.anticanonical_exists

theorem canonicalCycle_spec : M.IsAnticanonical M.canonicalCycle :=
  Classical.choose_spec M.anticanonical_exists

def logPower (extra : ℕ) : ℕ :=
  (∏ i : ι, (logClass M.canonicalCycle i).den) * (extra + 1)

theorem logPower_pos (extra : ℕ) : 0 < M.logPower extra :=
  Nat.mul_pos (Finset.prod_pos fun i _ => (logClass M.canonicalCycle i).den_pos)
    (Nat.succ_pos extra)

theorem divides_logPower (extra : ℕ) (i : ι) :
    (logClass M.canonicalCycle i).den ∣ M.logPower extra := by
  apply dvd_mul_of_dvd_left
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

def logOrder (extra : ℕ) : ICycle ι := fun i =>
  -(((M.logPower extra / (logClass M.canonicalCycle i).den : ℕ) : ℤ) *
    (logClass M.canonicalCycle i).num)

private theorem clear_order (q : ℚ) (n : ℕ) (h : q.den ∣ n) :
    ((-(((n / q.den : ℕ) : ℤ) * q.num) : ℤ) : ℚ) = -(n : ℚ) * q := by
  have hn : ((n / q.den : ℕ) : ℚ) * (q.den : ℚ) = n := by
    exact_mod_cast Nat.div_mul_cancel h
  have hq : (q.num : ℚ) = q * q.den :=
    (div_eq_iff (by exact_mod_cast (Nat.ne_of_gt q.den_pos) : (q.den : ℚ) ≠ 0)).mp q.num_div_den
  rw [Int.cast_neg,Int.cast_mul,Int.cast_natCast,hq,← hn]
  ring

theorem logOrder_eq (extra : ℕ) (i : ι) :
    (M.logOrder extra i : ℚ) = -(M.logPower extra : ℚ) * logClass M.canonicalCycle i :=
  clear_order _ _ (M.divides_logPower extra i)

theorem logOrder_degree (extra : ℕ) (i : ι) :
    M.irow (M.logOrder extra) i = (M.logPower extra : ℤ) * (M.valency i - 2) := by
  have h : (M.irow (M.logOrder extra) i : ℚ) =
      (M.logPower extra : ℚ) * ((M.valency i : ℚ) - 2) := by
    rw [← M.row_cast]
    calc
      _ = -(M.logPower extra : ℚ) * M.row (logClass M.canonicalCycle) i := by
        unfold row
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [castCycle_apply,M.logOrder_eq]
        ring
      _ = _ := by rw [M.logClass_row M.canonicalCycle_spec]; ring
  exact_mod_cast h

end QHD.Numerical.Intersection

#print axioms QHD.Numerical.Intersection.canonicalCycle_spec
#print axioms QHD.Numerical.Intersection.logOrder_eq
#print axioms QHD.Numerical.Intersection.logOrder_degree
