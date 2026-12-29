import QHD.Log.AxisResidue

/-! # The induced operator on the intersection of two line charts

Descend a derivation on the common function field through the actual
affine quotient. Both the equation and the twisting frame may have
a constant factor in their change of trivialization.
-/

noncomputable section

namespace QHD.Log
open LaurentPolynomial QHD.Numerical

variable {K H R : Type*} [Field K] [Field H] [Algebra K H] [CommRing R]
    {P : Plane K H} {U : Chart P} {j : R →+* H}

structure LaurentQuotient (U : Chart P) (j : R →+* H) where
  proj : R →+* LaurentPolynomial K
  onto : Function.Surjective proj
  kernel : ∀ t, proj t = 0 ↔ U.vanishes (j t)
  scalar : ∀ c : K, ∃ t, j t = algebraMap K H c ∧ proj t = C c

namespace LaurentQuotient

def Represents (q : LaurentQuotient U j) (a : H) (p : LaurentPolynomial K) : Prop :=
  ∃ t, j t = a ∧ q.proj t = p

variable {q : LaurentQuotient U j} {a b : H} {p r : LaurentPolynomial K}

theorem Represents.add (h : q.Represents a p) (g : q.Represents b r) :
    q.Represents (a+b) (p+r) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x+y,map_add j x y,map_add q.proj x y⟩

theorem Represents.mul (h : q.Represents a p) (g : q.Represents b r) :
    q.Represents (a*b) (p*r) := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  exact ⟨x*y,map_mul j x y,map_mul q.proj x y⟩

theorem Represents.equal (h : q.Represents a p) (g : q.Represents b r)
    (e : U.vanishes (a-b)) : p = r := by
  obtain ⟨x,rfl,rfl⟩ := h
  obtain ⟨y,rfl,rfl⟩ := g
  rwa [← sub_eq_zero,← map_sub,q.kernel,map_sub]

/-- The descended derivation intertwines every lift, including the
lifts of the other chart's coordinate and conormal generator. -/
theorem descend (q : LaurentQuotient U j) (δ : Derivation K H H)
    (reg : ∀ x, ∃ y, j y = δ (j x))
    (pres : ∀ x, U.vanishes x → U.vanishes (δ x)) :
    ∃ D : LineDerivation K, ∀ {a p}, q.Represents a p → q.Represents (δ a) (D p) := by
  have lift (p : LaurentPolynomial K) : ∃ r, ∀ a, q.Represents a p → q.Represents (δ a) r := by
    obtain ⟨x,rfl⟩ := q.onto p
    obtain ⟨y,hy⟩ := reg x
    refine ⟨q.proj y,?_⟩
    rintro _ ⟨t,rfl,ht⟩
    obtain ⟨z,hz⟩ := reg t
    refine ⟨z,hz,?_⟩
    have e : U.vanishes (j (t-x)) := (q.kernel _).mp (by rw [map_sub,ht,sub_self])
    rw [← sub_eq_zero,← map_sub,q.kernel,map_sub,hz,hy,← map_sub,← map_sub]
    exact pres _ e
  choose D hD using lift
  have rep (p : LaurentPolynomial K) : ∃ a, q.Represents a p := by
    obtain ⟨x,rfl⟩ := q.onto p
    exact ⟨j x,x,rfl,rfl⟩
  have eq {p r : LaurentPolynomial K} {a : H}
      (h : q.Represents a p) (g : q.Represents a r) : p = r := by
    apply h.equal g
    rw [sub_self]
    exact ⟨0,U.R.zero_mem,(mul_zero _).symm⟩
  let d : LaurentPolynomial K →ₗ[K] LaurentPolynomial K :=
    { toFun := D
      map_add' := by
        intro p r
        obtain ⟨a,ha⟩ := rep p
        obtain ⟨b,hb⟩ := rep r
        have h := hD _ _ (ha.add hb)
        rw [map_add] at h
        exact eq h ((hD _ _ ha).add (hD _ _ hb))
      map_smul' := by
        intro c p
        obtain ⟨a,ha⟩ := rep p
        have hc : q.Represents (algebraMap K H c) (C c) := q.scalar c
        have h := hD _ _ (hc.mul ha)
        rw [← Algebra.smul_def,Derivation.map_smul,Algebra.smul_def] at h
        change D (c • p) = c • D p
        rw [smul_eq_C_mul,smul_eq_C_mul]
        exact eq h (hc.mul (hD _ _ ha)) }
  have leib (p r : LaurentPolynomial K) : d (p*r) = p • d r + r • d p := by
    obtain ⟨a,ha⟩ := rep p
    obtain ⟨b,hb⟩ := rep r
    have h := hD _ _ (ha.mul hb)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
    rw [smul_eq_mul,smul_eq_mul]
    exact eq h ((ha.mul (hD _ _ hb)).add (hb.mul (hD _ _ ha)))
  exact ⟨Derivation.mk' d leib,fun {a p} h => hD p a h⟩

variable {ι : Type*} [Fintype ι] {M : Intersection ι} {i : ι}

theorem product (q : LaurentQuotient U j) (M : Intersection ι) (i : ι)
    (s : ι → H) (c : ι → K) (h : ∀ k, q.Represents (s k) (C (c k) * T (-M.entry i k)))
    {W : ICycle ι} (hW : 0 ≤ W) :
    q.Represents (equationProduct s W) (C (equationProduct c W) * T (-M.irow W i)) := by
  unfold Represents at h
  choose x hx hq using h
  have ht (F : Finset ι) :
      (∏ k ∈ F, (T (-M.entry i k) : LaurentPolynomial K) ^ (W k).toNat) =
        T (-(∑ k ∈ F, M.entry i k * W k)) := by
    classical
    induction F using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.sum_empty,neg_zero,T_zero]
    | @insert k F hk ih =>
      rw [Finset.prod_insert hk,Finset.sum_insert hk,ih,T_pow,← T_add]
      congr 1
      rw [Int.toNat_of_nonneg (show 0 ≤ W k from hW k)]
      ring
  refine ⟨equationProduct x W,?_,?_⟩
  · simp only [equationProduct,map_prod,map_pow,hx]
  · simp only [equationProduct,map_prod,map_pow,hq,mul_pow,Finset.prod_mul_distrib,ht,
      Intersection.irow]

end LaurentQuotient

/-- Cancel both degree shifts in the Laurent ring. The constants for
the normal equation and the twisting generator need not coincide. -/
theorem overlap_of_units {A B A' B' : Polynomial K} {l e : ℤ} {c d : K}
    (D : LineDerivation K) (hc : c ≠ 0) (ha : D (T 1) = A.toLaurent)
    (hw : D (T (-1)) = C d * T l * invert A'.toLaurent)
    (hu : D (C c * T (-e)) + B.toLaurent * (C c * T (-e)) =
      (C d * T l * invert B'.toLaurent) * (C c * T (-e))) :
    ConormalOverlap l e A B := by
  have h (n : ℤ) : (T n : LaurentPolynomial K) * T (-n) = 1 := by
    rw [← T_add,add_neg_cancel,T_zero]
  have e₁ : D (C c * T (-e)) = C c * D (T (-e)) := by
    rw [← smul_eq_C_mul,Derivation.map_smul,smul_eq_C_mul]
  have e₂ : D (T (-e)) + B.toLaurent * T (-e) =
      (C d * T l * invert B'.toLaurent) * T (-e) := by
    rw [e₁] at hu
    have hcc : (C c : LaurentPolynomial K) * C (c⁻¹) = 1 := by
      rw [← map_mul,mul_inv_cancel₀ hc,map_one]
    linear_combination C (c⁻¹) * hu -
      (D (T (-e)) + B.toLaurent * T (-e) - (C d * T l * invert B'.toLaurent) * T (-e)) * hcc
  refine ⟨D,Polynomial.C d * A',Polynomial.C d * B',ha,?_,?_⟩
  · rw [hw,map_mul Polynomial.toLaurent,Polynomial.toLaurent_C,map_mul invert,invert_C]
    linear_combination (C d * invert A'.toLaurent) * h l
  · rw [e₂,map_mul Polynomial.toLaurent,Polynomial.toLaurent_C,map_mul invert,invert_C]
    have he : T (-e) * T (e-l) = (T (-l) : LaurentPolynomial K) := by
      rw [← T_add,show -e + (e-l) = -l by ring]
    rw [mul_assoc _ (T (-e)),he]
    linear_combination (C d * invert B'.toLaurent) * h l

end QHD.Log

#print axioms QHD.Log.LaurentQuotient.descend
#print axioms QHD.Log.LaurentQuotient.product
#print axioms QHD.Log.overlap_of_units
