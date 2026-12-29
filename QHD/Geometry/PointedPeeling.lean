import QHD.Geometry.CycleDimensions

/-! # Lifting from a fixed component on a rational resolution

Keeping one copy of Eᵢ throughout the induction changes the degree by
−Eᵢ. Rationality on both T and T + Eᵢ supplies the removable component.
-/

namespace QHD.Geometry
open QHD.Numerical QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι}

theorem pointed_peel (hr : M.RationalNumerical) (i : ι) (T : ICycle ι)
    (ht : 0 ≤ T) (hn : T ≠ 0) :
    ∃ j, 0 < T j ∧ M.irow (basisCycle i) j + M.irow (T - basisCycle j) j ≤ 1 := by
  by_contra bad
  have pos (j : ι) :
      0 ≤ T j * (M.irow T j - (2 + M.entry j j)) + M.entry i j * T j := by
    by_cases hj : 0 < T j
    · have h : 1 < M.irow (basisCycle i) j + M.irow (T - basisCycle j) j :=
        lt_of_not_ge (fun e => bad ⟨j,hj,e⟩)
      have e : M.irow (T - basisCycle j) j = M.irow T j - M.entry j j := by
        simp only [irow,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
        rw [show (∑ k, M.entry j k * basisCycle j k) = M.entry j j from M.irow_basis_self j]
      have a : M.irow (basisCycle i) j = M.entry i j := by
        rw [M.symm i j]
        simp [irow,basisCycle,mul_ite]
      have p := mul_nonneg (ht j)
        (show 0 ≤ M.irow T j - (2 + M.entry j j) + M.entry i j by omega)
      linarith
    · have hz := le_antisymm (le_of_not_gt hj) (ht j)
      simp [hz]
  have sum : 0 ≤ M.canonicalExpression T + M.irow T i := by
    unfold canonicalExpression irow
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun j _ => pos j
  have hne : bump T i ≠ 0 := by
    intro e
    have h := congrFun e i
    rw [bump_eq_add_basis,Pi.add_apply,basisCycle_same,Pi.zero_apply] at h
    have t : 0 ≤ T i := ht i
    omega
  have a := hr T ht hn
  have b := hr (bump T i) (by rw [bump_eq_add_basis]; exact add_nonneg ht (basis_nonneg i)) hne
  rw [M.canonicalExpression_bump] at b
  omega

theorem CycleDimensions.at_component {P : CycleDimensions ι} (v : P.Valid)
    (l : P.Line M 0) (hr : M.RationalNumerical) (i : ι) :
    P.h (basisCycle i) = 0 := by
  obtain ⟨D,hD,e⟩ := v.stable _ (basis_nonneg i)
  suffices hh : P.q1 (basisCycle i) D = 0 by rw [e,hh,Int.ofNat_zero]
  refine effective_cycle_induction
    (fun T j => M.irow (basisCycle i) j + M.irow (T - basisCycle j) j ≤ 1)
    (fun T => P.q1 (basisCycle i) T = 0) (pointed_peel hr i)
    (v.zero _ (basis_nonneg i)).2 ?_ D hD
  intro T j ht hj hrow ih
  have u := (l _ _ j (basis_nonneg i) (sub_basis_nonneg ht hj)).2.2
  rw [bump_sub_basis,ih,Pi.zero_apply] at u
  omega

end QHD.Geometry
