import QHD.Log.PolynomialFields

/-! The two distinguished points may both lie in the same affine chart.
The slope of B is e times the quadratic coefficient of A. -/

noncomputable section

namespace QHD.Log.PolynomialField
open Polynomial QHD.Algebra

variable {K N V : Type*} [Field K] [AddCommGroup N] [Module K N]
    [AddCommGroup V] [Module K V] {n : N →ₗ[K] V} {e : ℤ}

private theorem two_roots {a b : K} (hab : a ≠ b) {p : Polynomial K}
    (h : AtInfinity (0+2) p) (ha : p.eval a = 0) (hb : p.eval b = 0) :
    p = C (p.coeff 2) * ((X - C a) * (X - C b)) := by
  classical
  have hc : ({a,b} : Finset K).card = 2 := by simp [hab]
  have hr := tangent_shape (s := ({a,b} : Finset K)) (a := id)
    (fun _ _ _ _ eq => eq) h (by rw [hc]; decide) (by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ha
      · exact hb)
  rw [hc] at hr
  simpa [nodePolynomial,hab] using hr

private theorem affine_normal {p q : Polynomial K}
    (h : ConormalOverlap 0 e p q) :
    q = C (q.coeff 0) + X * C ((e : K) * p.coeff 2) := by
  obtain ⟨hl,hs⟩ := normal_shape (m := 0+2) (t := 2) (by decide) (by decide)
    h.regularity.1 h.regularity.2
  change q.coeff 1 = (e : K) * p.coeff 2 at hs
  rw [degree_lt_iff_coeff_zero] at hl
  apply Polynomial.ext
  intro k
  match k with
  | 0 => simp
  | 1 => rw [hs]; simp [coeff_X_mul]
  | k+2 =>
    rw [hl (k+2) (by omega),coeff_add,coeff_X_mul]
    rw [coeff_C_of_ne_zero (by omega), coeff_C_of_ne_zero (by omega)]
    exact (add_zero (0 : K)).symm

/-- The actual polynomial reading gives endpoint transport over every field.
The degree bounds, rather than equality of polynomial functions on the
rational points, give injectivity. -/
theorem chain_endpoints (D : PolynomialField n 0 e) (he : e ≤ 0) {a b : K}
    (hab : a ≠ b) (ha : ∀ x, (D.A x).eval a = 0)
    (hb : ∀ x, (D.A x).eval b = 0) :
    Function.Injective (D.fibre a) ∧ ∀ x,
      D.fibre b x = ((D.fibre a x).1 + ((-e).toNat : K) * (D.fibre a x).2,
        -(D.fibre a x).2) := by
  have shapes (x : V) := two_roots hab (D.overlap x).regularity.1 (ha x) (hb x)
  have normals (x : V) := affine_normal (D.overlap x)
  have da (x : V) : (D.A x).derivative.eval a = (D.A x).coeff 2 * (a-b) := by
    conv => lhs; rw [shapes x]
    simp [derivative_mul]
  have db (x : V) : (D.A x).derivative.eval b = (D.A x).coeff 2 * (b-a) := by
    conv => lhs; rw [shapes x]
    simp [derivative_mul]
  have ev (x : V) (z : K) : (D.B x).eval z =
      (D.B x).coeff 0 + z * ((e : K) * (D.A x).coeff 2) := by
    conv => lhs; rw [normals x]
    simp
  have cast : ((-e).toNat : K) = -(e : K) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
  constructor
  · intro x y hxy
    have hz : D.fibre a (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have hp : (D.A (x-y)).coeff 2 = 0 := by
      have hd : (D.A (x-y)).coeff 2 * (a-b) = 0 := by
        simpa only [fibre_apply,da,Prod.snd_zero] using congrArg Prod.snd hz
      exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hab)
    have hq : (D.B (x-y)).coeff 0 = 0 := by
      have hv : (D.B (x-y)).eval a = 0 := congrArg Prod.fst hz
      simpa only [ev,hp,mul_zero,add_zero] using hv
    apply sub_eq_zero.mp
    apply D.faithful
    · simpa only [hp,map_zero,zero_mul] using shapes (x-y)
    · simpa only [hp,hq,mul_zero,map_zero,add_zero] using normals (x-y)
  · intro x
    rw [fibre_apply,fibre_apply,da,db,ev,ev,cast]
    congr 1 <;> ring

theorem chain (D : PolynomialField n 0 e) (he : e ≤ 0) {a b : K} (hab : a ≠ b)
    (ha : ∀ x, (D.A x).eval a = 0) (hb : ∀ x, (D.A x).eval b = 0) :
    ChainReading (-e).toNat (D.fibre a) (D.fibre b) := by
  intro x
  have hp := two_roots hab (D.overlap x).regularity.1 (ha x) (hb x)
  have hq := affine_normal (D.overlap x)
  let c := (D.A x).coeff 2
  let v := (D.B x).coeff 0
  have da : (D.A x).derivative.eval a = c * (a-b) := by
    conv => lhs; rw [hp]
    simp [derivative_mul,c]
  have db : (D.A x).derivative.eval b = c * (b-a) := by
    conv => lhs; rw [hp]
    simp [derivative_mul,c]
  have ev (z : K) : (D.B x).eval z = v + z * ((e : K) * c) := by
    conv => lhs; rw [hq]
    simp [v,c]
  have cast : ((-e).toNat : K) = -(e : K) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg]
  let α := (D.B x).eval a
  let β := c * (a-b)
  let d := (-e).toNat
  refine ⟨C α,C β,C (α + (d : K)*β),C (-β),?_,?_,?_,?_⟩
  · intro z hz
    simp only [eval_C]
    constructor
    · linear_combination -β * euler_monomial d z
    · field_simp
      <;> ring
  · rw [fibre_apply,da,eval_C,eval_C]
  · rw [fibre_apply,db,eval_C,eval_C]
    dsimp only [α,β,d]
    rw [ev,ev,cast]
    congr 1 <;> ring
  · intro hα hβ
    have hu : (D.B x).eval a = 0 := by
      simpa only [α,eval_C,eval_zero] using congrArg (fun p : Polynomial K => p.eval a) hα
    have hw : c * (a-b) = 0 := by
      simpa only [β,eval_C,eval_zero] using congrArg (fun p : Polynomial K => p.eval a) hβ
    have hc : c = 0 := (mul_eq_zero.mp hw).resolve_right (sub_ne_zero.mpr hab)
    rw [ev,hc,mul_zero,mul_zero,add_zero] at hu
    change D.A x = C c * ((X - C a) * (X - C b)) at hp
    change D.B x = C v + X * C ((e : K) * c) at hq
    apply D.faithful
    · simpa only [hc,map_zero,zero_mul] using hp
    · simpa only [hc,hu,mul_zero,map_zero,add_zero] using hq

end QHD.Log.PolynomialField

#print axioms QHD.Log.PolynomialField.chain
