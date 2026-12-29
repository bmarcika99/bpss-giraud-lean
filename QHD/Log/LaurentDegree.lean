import QHD.Log.LaurentQuotient

/-! # Recovering a transition exponent by counting sections

First clear the two Laurent denominators of a unit and its inverse.
Then count coefficients of the polynomials that glue. Only the
individual monomials need to be lifted.
-/

noncomputable section

namespace QHD.Log

variable {K : Type*} [Field K]

namespace AffineAxis

open Polynomial

private theorem factor_X (n : ℕ) {p q : Polynomial K} (h : p*q = X^n) :
    ∃ (c : K) (k : ℕ), c ≠ 0 ∧ p = C c * X^k := by
  induction n generalizing p q with
  | zero =>
    rw [pow_zero] at h
    obtain ⟨c,hc,e⟩ := Polynomial.isUnit_iff.mp
      (isUnit_iff_dvd_one.mpr (show p ∣ 1 from ⟨q,h.symm⟩))
    exact ⟨c,0,hc.ne_zero,by rw [pow_zero,mul_one,e]⟩
  | succ n ih =>
    rw [pow_succ'] at h
    have d : X ∣ p*q := ⟨X^n,h⟩
    rcases (show Prime (X : Polynomial K) from prime_X).dvd_or_dvd d with ⟨r,rfl⟩ | ⟨r,rfl⟩
    · have e : r*q = X^n := by
        apply mul_left_cancel₀ (show (X : Polynomial K) ≠ 0 from X_ne_zero)
        rw [← mul_assoc,h]
      obtain ⟨c,k,hc,he⟩ := ih e
      exact ⟨c,k+1,hc,by rw [he,pow_succ]; ring⟩
    · have e : p*r = X^n := by
        apply mul_left_cancel₀ (show (X : Polynomial K) ≠ 0 from X_ne_zero)
        rw [mul_left_comm,h]
      exact ih e

theorem laurent_unit {u v : LaurentPolynomial K} (h : u*v = 1) :
    ∃ (c : K) (n : ℤ), c ≠ 0 ∧ u = LaurentPolynomial.C c * LaurentPolynomial.T n := by
  obtain ⟨a,p,hp⟩ := LaurentPolynomial.exists_T_pow u
  obtain ⟨b,q,hq⟩ := LaurentPolynomial.exists_T_pow v
  have he : p*q = X^(a+b) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul,hp,hq,mul_mul_mul_comm,h,one_mul,← LaurentPolynomial.T_add,
      Polynomial.toLaurent_X_pow,Nat.cast_add]
  obtain ⟨c,k,hc,hk⟩ := factor_X _ he
  refine ⟨c,(k : ℤ) - a,hc,?_⟩
  rw [hk,map_mul,Polynomial.toLaurent_C,Polynomial.toLaurent_X_pow] at hp
  apply (LaurentPolynomial.isUnit_T (R := K) (a : ℤ)).mul_left_inj.mp
  rw [← hp,mul_assoc,← LaurentPolynomial.T_add,sub_add_cancel]

end AffineAxis

open LaurentPolynomial

theorem LaurentQuotient.Represents.equal_iff {H R : Type*} [Field H] [Algebra K H]
    [CommRing R] {P : Plane K H} {U : Chart P} {j : R →+* H} {Q : LaurentQuotient U j}
    {x y : H} {p q : LaurentPolynomial K} (h : Q.Represents x p) (g : Q.Represents y q) :
    U.vanishes (x-y) ↔ p = q := by
  obtain ⟨s,rfl,rfl⟩ := h
  obtain ⟨t,rfl,rfl⟩ := g
  rw [← map_sub,← Q.kernel,map_sub,sub_eq_zero]

theorem laurent_glue {p q : Polynomial K} {c : K} {l : ℤ}
    (h : p.toLaurent = C c * T l * invert q.toLaurent) : AtInfinity l p := by
  refine ⟨Polynomial.C c * q,?_⟩
  rw [h,map_mul Polynomial.toLaurent,Polynomial.toLaurent_C,map_mul invert,invert_C]
  ring

theorem laurent_monomial {c : K} (hc : c ≠ 0) {l : ℤ} (k : ℕ) (hk : (k : ℤ) ≤ l) :
    ∃ q : Polynomial K, (Polynomial.X ^ k : Polynomial K).toLaurent =
      C c * T l * invert q.toLaurent := by
  refine ⟨Polynomial.C (c⁻¹) * Polynomial.X ^ (l-k).toNat,?_⟩
  rw [Polynomial.toLaurent_X_pow,map_mul Polynomial.toLaurent,Polynomial.toLaurent_C,
    Polynomial.toLaurent_X_pow,map_mul invert,invert_C,invert_T,
    Int.toNat_of_nonneg (show 0 ≤ l - (k : ℤ) by omega),
    mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul,← T_add]
  congr 1
  ring

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem coefficient_count (p : V →ₗ[K] Polynomial K) (hp : Function.Injective p)
    (l : ℤ) (bound : ∀ y, AtInfinity l (p y))
    (lift : ∀ k : ℕ, (k : ℤ) ≤ l → ∃ y, p y = Polynomial.X ^ k) :
    (Module.finrank K V : ℤ) = max 0 (l+1) := by
  classical
  let d := (l+1).toNat
  let m : V →ₗ[K] (Fin d → K) :=
    LinearMap.pi fun i => (Polynomial.lcoeff K i.val).comp p
  have hi : Function.Injective m := by
    intro x y he
    apply hp
    apply Polynomial.ext
    intro k
    by_cases h : k < d
    · exact congrFun he ⟨k,h⟩
    · have h' : l < (k : ℤ) := by unfold d at h; omega
      rw [(bound x).coeff_zero k h',(bound y).coeff_zero k h']
  have ex (i : Fin d) : ∃ y, p y = Polynomial.X ^ i.val := by
    apply lift
    have lt := i.isLt
    unfold d at lt
    omega
  choose v hv using ex
  have hs : Function.Surjective m := by
    intro f
    refine ⟨∑ i, f i • v i,?_⟩
    funext j
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j]
    · rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change f j * (p (v j)).coeff j.val = _
      simp [hv,Polynomial.coeff_X_pow]
    · intro i _ ne
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      change f i * (p (v i)).coeff j.val = _
      have h : i.val ≠ j.val := fun e => ne (Fin.ext e)
      simp [hv,Polynomial.coeff_X_pow,h,Ne.symm h]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  have e : Module.finrank K V = d := by
    rw [(LinearEquiv.ofBijective m ⟨hi,hs⟩).finrank_eq]
    simp
  rw [e]
  unfold d
  omega

end QHD.Log

#print axioms QHD.Log.AffineAxis.laurent_unit
#print axioms QHD.Log.coefficient_count
