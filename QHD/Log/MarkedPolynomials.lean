import QHD.Algebra.Interpolation

/-!
# The two charts of a marked exceptional line

Regularity at infinity for p in the degree-m frame means exactly that
p(z) = z^m q(1/z) in the Laurent ring for a polynomial q. This makes
sense for negative m as well. In particular no argument about the
degree of the zero polynomial needs to be built into the chart data.
-/

noncomputable section

namespace QHD.Log
open Polynomial QHD.Algebra

variable {K : Type*} [Field K]

def AtInfinity (m : ℤ) (p : Polynomial K) : Prop :=
  ∃ q : Polynomial K, p.toLaurent =
    LaurentPolynomial.invert q.toLaurent * LaurentPolynomial.T m

theorem AtInfinity.coeff_zero {p : Polynomial K} {m : ℤ} (h : AtInfinity m p)
    (n : ℕ) (hn : m < (n : ℤ)) : p.coeff n = 0 := by
  obtain ⟨q,hq⟩ := h
  rw [← Polynomial.trunc_toLaurent p,hq]
  clear hq
  refine q.induction_on' ?_ ?_
  · intro f g hf hg
    rw [map_add Polynomial.toLaurent,map_add LaurentPolynomial.invert,add_mul,
      map_add LaurentPolynomial.trunc,coeff_add,hf,hg,add_zero]
  · intro i a
    rw [Polynomial.toLaurent_C_mul_T,map_mul LaurentPolynomial.invert,LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T,LaurentPolynomial.mul_T_assoc,
      LaurentPolynomial.trunc_C_mul_T]
    split
    · have hne : (-(i : ℤ) + m).toNat ≠ n := by omega
      simp [coeff_monomial,Finsupp.single_apply,hne,Ne.symm hne]
    · simp

variable {ι : Type*} [DecidableEq ι]

theorem node_high (s : Finset ι) (a : ι → K) :
    (nodePolynomial s a).coeff s.card = 1 ∧
    ∀ n : ℕ, s.card < n → (nodePolynomial s a).coeff n = 0 := by
  have hd : (nodePolynomial s a).natDegree = s.card :=
    natDegree_finsetProd_X_sub_C_eq_card s a
  have hm : (nodePolynomial s a).Monic := monic_prod_X_sub_C a s
  constructor
  · rw [← hd]
    exact hm
  · intro n hn
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)

/-- An affine tangent coefficient vanishing at all t marks and regular
in a frame of degree at most t is its t-th coefficient times P. -/
theorem tangent_shape {s : Finset ι} {a : ι → K}
    (ha : Set.InjOn a (↑s : Set ι)) {m : ℤ} {p : Polynomial K}
    (hp : AtInfinity m p) (hm : m ≤ (s.card : ℤ))
    (hz : ∀ i ∈ s, p.eval (a i) = 0) :
    p = C (p.coeff s.card) * nodePolynomial s a := by
  apply Polynomial.eq_of_degree_sub_lt_of_eval_index_eq s ha
  · rw [degree_lt_iff_coeff_zero]
    intro n hn
    rw [coeff_sub,coeff_C_mul]
    rcases hn.eq_or_lt with he | hlt
    · subst n
      rw [(node_high s a).1,mul_one,sub_self]
    · rw [hp.coeff_zero n (by omega),(node_high s a).2 n hlt,mul_zero,sub_zero]
  · intro i hi
    have e : (nodePolynomial s a).eval (a i) = 0 := by
      unfold nodePolynomial
      rw [eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    rw [hz i hi,eval_mul,e,mul_zero]

theorem tangent_derivative {s : Finset ι} {a : ι → K} {p : Polynomial K}
    (h : p = C (p.coeff s.card) * nodePolynomial s a) (z : K) :
    p.derivative.eval z = (nodePolynomial s a).derivative.eval z * p.coeff s.card := by
  calc
    _ = (C (p.coeff s.card) * nodePolynomial s a).derivative.eval z :=
      congrArg (fun q : Polynomial K => q.derivative.eval z) h
    _ = _ := by rw [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C,mul_comm]

/-- For normal coordinates v = z^d u and w = 1/z the numerator is
z B + d A. The parameter e is the self-intersection, so e = -d.
Taking its coefficient of degree t fixes the sign at infinity. -/
theorem normal_shape {m : ℤ} {t : ℕ} (ht : 0 < t) (hm : m ≤ (t : ℤ))
    {A B : Polynomial K} {e : K}
    (hA : AtInfinity m A) (hB : AtInfinity (m-1) (X*B - C e*A)) :
    B.degree < (t : WithBot ℕ) ∧ B.coeff (t-1) = e * A.coeff t := by
  have h (n : ℕ) (hn : t ≤ n+1) : B.coeff n = e * A.coeff (n+1) := by
    have he := hB.coeff_zero (n+1) (by omega)
    rw [coeff_sub,coeff_X_mul,coeff_C_mul,sub_eq_zero] at he
    exact he
  constructor
  · rw [degree_lt_iff_coeff_zero]
    intro n hn
    rw [h n (by omega),hA.coeff_zero (n+1) (by omega),mul_zero]
  · simpa only [Nat.sub_add_cancel ht] using h (t-1) (by omega)

end QHD.Log

#print axioms QHD.Log.AtInfinity.coeff_zero
#print axioms QHD.Log.tangent_shape
#print axioms QHD.Log.tangent_derivative
#print axioms QHD.Log.normal_shape
