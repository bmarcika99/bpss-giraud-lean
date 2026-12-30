import QHD.Log.MarkedPolynomials
import Mathlib.RingTheory.Derivation.Basic

/-!
# Changing the conormal generator on the punctured line

Write η = z^(-l) η' for the twisting frame, v = z^(-e)u for the
conormal generator, and w = 1/z. Here e is the self-intersection.
The field acts on functions by δ and on the conormal line by the
first-order operator f u ↦ (δ(f) + B f) u. Its coefficients in the
second chart are required to be polynomials in w.
-/

noncomputable section

namespace QHD.Log
open LaurentPolynomial

variable {K : Type*} [Field K]

abbrev LineDerivation (K : Type*) [Field K] :=
  Derivation K (LaurentPolynomial K) (LaurentPolynomial K)

/-- The logarithmic derivative on all integral monomials at once. -/
def monomialLog (D : LineDerivation K) : ℤ →+ LaurentPolynomial K where
  toFun n := D (T n) * T (-n)
  map_zero' := by rw [T_zero,D.map_one_eq_zero,zero_mul]
  map_add' m n := by
    have hu (j : ℤ) : (T j : LaurentPolynomial K) * T (-j) = 1 := by
      rw [← T_add,add_neg_cancel,T_zero]
    rw [T_add,show -(m+n) = -m + -n by ring,T_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    calc
      _ = D (T m) * T (-m) * (T n * T (-n)) +
          D (T n) * T (-n) * (T m * T (-m)) := by ring
      _ = _ := by rw [hu,hu,mul_one,mul_one]

theorem log_monomial (D : LineDerivation K) (n : ℤ) :
    D (T n) * T (-n) = (n : LaurentPolynomial K) * (D (T 1) * T (-1)) := by
  change monomialLog D n = (n : LaurentPolynomial K) * monomialLog D 1
  calc
    _ = monomialLog D (n • (1 : ℤ)) := by rw [zsmul_eq_mul,Int.cast_id,mul_one]
    _ = n • monomialLog D (1 : ℤ) := by rw [map_zsmul]
    _ = _ := by rw [zsmul_eq_mul]

def ConormalOverlap (l e : ℤ) (A B : Polynomial K) : Prop :=
  ∃ (D : LineDerivation K) (a b : Polynomial K),
    D (T 1) = A.toLaurent ∧
    D (T (-1)) * T (-l) = invert a.toLaurent ∧
    (D (T (-e)) + B.toLaurent * T (-e)) * T (e-l) = invert b.toLaurent

theorem ConormalOverlap.regularity {l e : ℤ} {A B : Polynomial K}
    (h : ConormalOverlap l e A B) :
    AtInfinity (l+2) A ∧
    AtInfinity (l+1) (Polynomial.X * B - Polynomial.C (e : K) * A) := by
  obtain ⟨D,a,b,ha,hw,hv⟩ := h
  have ht : (T (-1) : LaurentPolynomial K) * T 1 = 1 := by
    rw [← T_add,neg_add_cancel,T_zero]
  have hunit : (T (-e) : LaurentPolynomial K) * T e = 1 := by
    rw [← T_add,neg_add_cancel,T_zero]
  constructor
  · refine ⟨-a,?_⟩
    have he := log_monomial D (-1)
    rw [neg_neg,Int.cast_neg,Int.cast_one,neg_one_mul,ha] at he
    rw [map_neg,map_neg,← hw,neg_mul,mul_T_assoc,
      show -l + (l+2) = (1:ℤ) + 1 by ring,← mul_T_assoc,he,neg_mul,mul_assoc,ht,mul_one,neg_neg]
  · refine ⟨b,?_⟩
    have he := log_monomial D (-e)
    rw [neg_neg,Int.cast_neg,ha] at he
    have hc : (Polynomial.C (e : K)).toLaurent = (e : LaurentPolynomial K) := by
      rw [map_intCast,map_intCast]
    rw [map_sub,map_mul,map_mul,Polynomial.toLaurent_X,hc,← hv,mul_T_assoc,
      show e-l+(l+1) = e+1 by ring,← mul_T_assoc,add_mul,he,
      mul_assoc B.toLaurent,hunit,mul_one,add_mul]
    rw [mul_assoc (-(e : LaurentPolynomial K)),mul_assoc A.toLaurent,ht,mul_one]
    ring

end QHD.Log

#print axioms QHD.Log.log_monomial
#print axioms QHD.Log.ConormalOverlap.regularity
