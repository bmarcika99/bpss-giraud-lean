import QHD.StacksBridge.CycleIdealProducts

/-!
# Indexing the actual ideals by effective cycle coefficients

The product is taken in Mathlib's commutative monoid of ideal-sheaf data.
Thus the ideal for D+E_i is literally the product of the ideal for D with
that for E_i. This is the numerical-to-geometric indexing, not a degree
calculation. No local freeness or intersection multiplicity is assumed here.
-/

noncomputable section

open AlgebraicGeometry
open scoped BigOperators

universe u v

namespace QHD.StacksBridge

variable {X : Scheme.{u}} {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The ideal of an effective cycle, with nonnegative integral coefficients. -/
def cycleIdeal (E : ι → X.IdealSheafData) (d : ι → ℕ) : X.IdealSheafData :=
  ∏ i, E i ^ d i

@[simp]
theorem cycleIdeal_zero (E : ι → X.IdealSheafData) : cycleIdeal E 0 = 1 := by
  unfold cycleIdeal
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one]

theorem cycleIdeal_add (E : ι → X.IdealSheafData) (d e : ι → ℕ) :
    cycleIdeal E (fun i => d i + e i) = cycleIdeal E d * cycleIdeal E e := by
  simp only [cycleIdeal, pow_add, Finset.prod_mul_distrib]

theorem cycleIdeal_single (E : ι → X.IdealSheafData) (i : ι) :
    cycleIdeal E (fun j => if j = i then 1 else 0) = E i := by
  unfold cycleIdeal
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Adding one component is multiplication by its ideal. -/
theorem cycleIdeal_bump (E : ι → X.IdealSheafData) (d : ι → ℕ) (i : ι) :
    cycleIdeal E (fun j => d j + if j = i then 1 else 0) = E i * cycleIdeal E d := by
  rw [cycleIdeal_add, cycleIdeal_single, mul_comm]

/-- The version using the integral cycle coordinates of the numerical proof.
Only nonnegative cycles will be used geometrically. -/
def integralCycleIdeal (E : ι → X.IdealSheafData) (D : ι → ℤ) : X.IdealSheafData :=
  cycleIdeal E (fun i => (D i).toNat)

@[simp]
theorem integralCycleIdeal_zero (E : ι → X.IdealSheafData) : integralCycleIdeal E 0 = 1 := by
  change cycleIdeal E 0 = 1
  exact cycleIdeal_zero E

theorem integralCycleIdeal_bump (E : ι → X.IdealSheafData) (D : ι → ℤ)
    (hD : ∀ j, 0 ≤ D j) (i : ι) :
    integralCycleIdeal E (fun j => D j + if j = i then (1 : ℤ) else 0) =
      E i * integralCycleIdeal E D := by
  unfold integralCycleIdeal
  have h : (fun j => (D j + if j = i then (1 : ℤ) else 0).toNat) =
      (fun j => (D j).toNat + if j = i then (1 : ℕ) else 0) := by
    funext j
    by_cases hj : j = i
    · have hj0 : 0 ≤ D j := hD j
      have hz : (if j = i then (1 : ℤ) else 0) = 1 := if_pos hj
      have hn : (if j = i then (1 : ℕ) else 0) = 1 := if_pos hj
      rw [hz, hn]
      omega
    · simp only [if_neg hj, add_zero]
  rw [h, cycleIdeal_bump]

end QHD.StacksBridge

#print axioms QHD.StacksBridge.cycleIdeal_zero
#print axioms QHD.StacksBridge.integralCycleIdeal_zero
#print axioms QHD.StacksBridge.cycleIdeal_add
#print axioms QHD.StacksBridge.cycleIdeal_bump
#print axioms QHD.StacksBridge.integralCycleIdeal_bump
