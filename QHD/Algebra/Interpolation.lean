import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-! The leading-coefficient identity in BPSS's zero-residue section
argument. The degree bound is stated using Polynomial.degree, so the
zero polynomial causes no exceptional case. -/

namespace QHD.Algebra

open Polynomial
variable {ι : Type*} [DecidableEq ι] {K : Type*} [Field K]

/-- The product of node differences, P'(a_i) for P = product (X-a_j). -/
noncomputable def nodeProduct (s : Finset ι) (a : ι → K) (i : ι) : K :=
  ∏ j ∈ s.erase i, (a i - a j)

/-- The polynomial with prescribed roots, using each node once. -/
noncomputable def nodePolynomial (s : Finset ι) (a : ι → K) : Polynomial K :=
  ∏ j ∈ s, (X - C (a j))

theorem nodeProduct_ne_zero (s : Finset ι) (a : ι → K)
    (ha : Set.InjOn a (↑s : Set ι)) {i : ι} (hi : i ∈ s) : nodeProduct s a i ≠ 0 := by
  classical
  unfold nodeProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro he
  have hj' := Finset.mem_erase.mp hj
  have he' : i = j := ha hi hj'.2 he
  exact hj'.1 he'.symm

theorem eval_derivative_nodePolynomial (s : Finset ι) (a : ι → K)
    {i : ι} (hi : i ∈ s) : (nodePolynomial s a).derivative.eval (a i) = nodeProduct s a i := by
  classical
  have h : nodePolynomial s a = (X - C (a i)) * ∏ j ∈ s.erase i, (X - C (a j)) := by
    exact (Finset.mul_prod_erase s (fun j => X - C (a j)) hi).symm
  rw [h, Polynomial.derivative_mul]
  simp [nodeProduct, Polynomial.eval_prod]

/-- Lagrange interpolation gives the top allowed coefficient, not
necessarily the leading coefficient if the degree drops. -/
theorem coefficient_eq_node_sum (s : Finset ι) (a : ι → K)
    (ha : Set.InjOn a (↑s : Set ι)) (B : Polynomial K)
    (hdeg : B.degree < (s.card : WithBot ℕ)) :
    B.coeff (s.card - 1) = ∑ j ∈ s, B.eval (a j) / nodeProduct s a j := by
  classical
  unfold nodeProduct
  -- Use the coefficient of the interpolation sum directly.
  calc
    B.coeff (s.card - 1) =
        (Lagrange.interpolate s a (fun j => B.eval (a j))).coeff (s.card - 1) :=
      congrArg (fun P : Polynomial K => P.coeff (s.card - 1))
        (Lagrange.eq_interpolate ha hdeg)
    _ = ∑ j ∈ s, B.eval (a j) / ∏ l ∈ s.erase j, (a j - a l) := by
      rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
      apply Finset.sum_congr rfl
      intro j hj
      have hb : (Lagrange.basis s a j).coeff (s.card - 1) =
          (∏ l ∈ s.erase j, (a j - a l))⁻¹ := by
        rw [← Lagrange.natDegree_basis ha hj, Polynomial.coeff_natDegree]
        rw [Lagrange.basis, Polynomial.leadingCoeff_prod]
        simp only [Lagrange.basisDivisor, Polynomial.leadingCoeff_mul,
          Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_sub_C, mul_one]
        rw [Finset.prod_inv_distrib]
      rw [Polynomial.coeff_C_mul, hb, div_eq_mul_inv]

end QHD.Algebra

#print axioms QHD.Algebra.eval_derivative_nodePolynomial
#print axioms QHD.Algebra.coefficient_eq_node_sum
