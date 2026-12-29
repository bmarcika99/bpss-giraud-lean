import QHD.Log.LaurentDegree

/-! # The points of intersection in the first affine line

The degree-one bound and the properness of the sum of the two ideals
give a root over the base field. The SNC minor makes the root simple.
The two evaluations agree on every ambient function.
-/

noncomputable section

namespace QHD.Log

variable {K : Type*} [Field K]

open LaurentPolynomial in
theorem degree_one {p q : Polynomial K} {c : K} (hc : c ≠ 0)
    (h : invert q.toLaurent = p.toLaurent * (C c * T (-1))) :
    AtInfinity 1 p := by
  apply laurent_glue (q := q) (c := c⁻¹)
  have he : (C (c⁻¹) * T 1) * (C c * T (-1)) = (1 : LaurentPolynomial K) := by
    rw [mul_mul_mul_comm,← map_mul,inv_mul_cancel₀ hc,map_one,← T_add,add_neg_cancel,T_zero,one_mul]
  rw [h,mul_left_comm (C (c⁻¹) * T 1),he,mul_one]

open Polynomial

theorem AtInfinity.affine_shape {p : Polynomial K} (h : AtInfinity 1 p) :
    p = C (p.coeff 0) + X * C (p.coeff 1) := by
  apply Polynomial.ext
  intro k
  match k with
  | 0 => simp
  | 1 => simp [coeff_X_mul]
  | k+2 =>
    rw [h.coeff_zero (k+2) (by omega),coeff_add,coeff_X_mul]
    rw [coeff_C_of_ne_zero (by omega),coeff_C_of_ne_zero (by omega)]
    exact (add_zero (0 : K)).symm

theorem AtInfinity.root {p : Polynomial K} (h : AtInfinity 1 p) (hu : ¬ IsUnit p) :
    ∃ a : K, p.eval a = 0 := by
  by_cases hn : p.coeff 1 = 0
  · have he : p = C (p.coeff 0) := by simpa only [hn,map_zero,mul_zero,add_zero] using h.affine_shape
    have hz : p.coeff 0 = 0 := by
      by_contra hc
      exact hu (Polynomial.isUnit_iff.mpr ⟨_,isUnit_iff_ne_zero.mpr hc,he.symm⟩)
    exact ⟨0,by rw [he,eval_C,hz]⟩
  · refine ⟨-p.coeff 0 / p.coeff 1,?_⟩
    have e (a : K) : p.eval a = p.coeff 0 + a * p.coeff 1 := by
      conv => lhs; rw [h.affine_shape]
      rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
    rw [e,div_mul_cancel₀ _ hn,add_neg_cancel]

theorem AtInfinity.root_unique {p : Polynomial K} (h : AtInfinity 1 p) {a b : K}
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hs : p.derivative.eval a ≠ 0) : a = b := by
  have hn : p.coeff 1 ≠ 0 := by
    rw [h.affine_shape] at hs
    simpa [derivative_mul] using hs
  rw [h.affine_shape,eval_add,eval_C,eval_mul,eval_X,eval_C] at ha hb
  exact mul_right_cancel₀ hn (add_left_cancel (ha.trans hb.symm))

variable {ι R T N : Type*} [CommRing R] [Algebra K R]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]

theorem AffineAxis.through {x : R} (L : AffineAxis K x) (φ : R →+* K)
    (hφ : ∀ c : K, φ (algebraMap K R c) = c) (hx : φ x = 0) :
    L.point (φ L.z) = φ := by
  have pre (p : Polynomial K) : ∃ t, L.proj t = p ∧ φ t = p.eval (φ L.z) := by
    refine p.induction_on' ?_ ?_
    · rintro p q ⟨t,ht,et⟩ ⟨u,hu,eu⟩
      exact ⟨t+u,by rw [map_add,ht,hu],by rw [map_add,et,eu,eval_add]⟩
    · intro n c
      rw [← C_mul_X_pow_eq_monomial]
      refine ⟨algebraMap K R c * L.z^n,?_,?_⟩
      · rw [map_mul,map_pow,L.coord,show L.proj (algebraMap K R c) = C c from L.proj.commutes c]
      · rw [map_mul,hφ,map_pow,eval_mul,eval_C,eval_pow,eval_X]
  ext r
  obtain ⟨t,ht,et⟩ := pre (L.proj r)
  obtain ⟨s,hs⟩ := (L.kernel (t-r)).mp (by rw [map_sub,ht,sub_self])
  rw [AffineAxis.point_apply,← et,← sub_eq_zero,← map_sub,hs,map_mul,hx,zero_mul]

open QHD.Numerical
variable [Fintype ι] [DecidableEq ι]

theorem AxisMarks.exists_of_degree (M : Intersection ι) (D : AffineNormal ι K R T N)
    (L : ∀ i, AffineAxis K (D.x i)) (snc : D.Transverse)
    (degree : ∀ i j, M.Adjacent i j → AtInfinity 1 ((L i).proj (D.x j)))
    (proper : ∀ i j, M.Adjacent i j → ¬ IsUnit ((L i).proj (D.x j))) :
    Nonempty (AxisMarks M D L) := by
  classical
  have ex (i j : ι) : ∃ a : K, M.Adjacent i j → (L i).point a (D.x j) = 0 := by
    by_cases e : M.Adjacent i j
    · obtain ⟨a,ha⟩ := (degree i j e).root (proper i j e)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (e h).elim⟩
  choose p hp using ex
  refine ⟨⟨p,?_⟩⟩
  intro i j e
  let φ := (L i).point (p i j)
  have hc (c : K) : φ (algebraMap K R c) = c := by
    unfold φ
    rw [AffineAxis.point_apply,show (L i).proj (algebraMap K R c) = C c from
      (L i).proj.commutes c,eval_C]
  have he := (L j).through φ hc (hp i j e)
  have h : (L j).point (φ (L j).z) (D.x i) = 0 := by
    rw [he]
    unfold φ
    rw [AffineAxis.point_apply,(L i).equation,eval_zero]
  have eq := (degree j i (M.adjacent_symm e)).root_unique
    (a := φ (L j).z) (b := p j i) h (hp j i (M.adjacent_symm e))
    ((L j).simple snc e.1 h)
  rw [← eq,he]

end QHD.Log

#print axioms QHD.Log.degree_one
#print axioms QHD.Log.AffineAxis.through
#print axioms QHD.Log.AxisMarks.exists_of_degree
