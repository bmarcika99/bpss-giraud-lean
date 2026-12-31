import QHD.StacksBridge.IntegralPrimitiveElement
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.Choose

/-! # Simple fibres of a finite extension

Write d x as a polynomial in the primitive element. After specialization
away from d, each root of the minimal polynomial defines a character
on the entire extension. A second nonzero scalar comes from the
derivative and ensures that all specialized roots are simple.
-/

noncomputable section

open Polynomial

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {R A : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A] [Module.Finite R A]
    {F : Type} [Field F]

theorem specialize_primitive_relation (a : A) (v : R →+* F) (z : F)
    (hz : (minpoly R a).eval₂ v z = 0) {P Q : Polynomial R}
    (h : aeval a P = aeval a Q) : eval₂RingHom v z P = eval₂RingHom v z Q := by
  obtain ⟨H, e⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite R a : IsIntegral R a)
    (show aeval a (P - Q) = 0 by rw [map_sub, h, sub_self])
  apply sub_eq_zero.mp
  rw [← map_sub, e, map_mul, show eval₂RingHom v z (minpoly R a) = 0 from hz, zero_mul]

theorem character_of_primitive_root (a : A) (d : R)
    (h : ∀ x : A, ∃ P : Polynomial R, aeval a P = algebraMap R A d * x)
    (v : R →+* F) (hd : v d ≠ 0) (z : F) (hz : (minpoly R a).eval₂ v z = 0) :
    ∃ φ : A →+* F, (∀ r, φ (algebraMap R A r) = v r) ∧ φ a = z := by
  choose P hP using h
  let ρ := eval₂RingHom v z
  let f (x : A) := ρ (P x) / v d
  have he (x : A) : v d * f x = ρ (P x) := mul_div_cancel₀ _ hd
  have hc (r : R) : ρ (C r) = v r := eval₂_C _ _
  have hv (r : R) : f (algebraMap R A r) = v r := by
    apply mul_left_cancel₀ hd
    rw [he, ← hc d, ← hc r, ← map_mul]
    apply specialize_primitive_relation a v z hz
    rw [hP, map_mul, aeval_C, aeval_C]
  have h₀ : f 0 = 0 := by simpa only [map_zero] using hv 0
  have h₁ : f 1 = 1 := by simpa only [map_one] using hv 1
  have hadd (x y : A) : f (x + y) = f x + f y := by
    apply mul_left_cancel₀ hd
    rw [mul_add, he, he, he, ← map_add]
    apply specialize_primitive_relation a v z hz
    rw [map_add, hP, hP, hP, mul_add]
  have hmul (x y : A) : f (x * y) = f x * f y := by
    apply mul_left_cancel₀ (mul_ne_zero hd hd)
    rw [mul_assoc, he, mul_mul_mul_comm (v d) (v d) (f x) (f y), he, he,
      ← hc d, ← map_mul, ← map_mul]
    apply specialize_primitive_relation a v z hz
    rw [map_mul, map_mul, aeval_C, hP, hP, hP]
    ac_rfl
  refine ⟨{ toFun := f, map_zero' := h₀, map_one' := h₁, map_add' := hadd, map_mul' := hmul },
    hv, ?_⟩
  change f a = z
  apply mul_left_cancel₀ hd
  have e : ρ (P a) = ρ (C d * X) :=
    specialize_primitive_relation a v z hz (by rw [hP, map_mul, aeval_C, aeval_X])
  rw [he, e, map_mul, hc, show ρ X = z from eval₂_X _ _]

theorem primitive_derivative_ne_zero [CharZero R] (a : A) :
    aeval a (derivative (minpoly R a)) ≠ 0 := by
  let K := FractionRing R
  let L := FractionRing A
  letI : Algebra K L := FractionRing.liftAlgebra R L
  have ha : IsIntegral R a := IsIntegral.of_finite R a
  have hi : IsIntegral K (algebraMap A L a) :=
    (ha.map (IsScalarTower.toAlgHom R A L)).tower_top
  have hs := (minpoly.irreducible hi).separable.aeval_derivative_ne_zero
    (minpoly.aeval K (algebraMap A L a))
  rw [minpoly.isIntegrallyClosed_eq_field_fractions K L ha, derivative_map,
    aeval_map_algebraMap, aeval_algebraMap_apply] at hs
  exact fun h => hs ((congrArg (algebraMap A L) h).trans (map_zero _))

theorem primitive_separable_locus [CharZero R] (a : A) (d : R) (hd : d ≠ 0)
    (h : ∀ x : A, ∃ P : Polynomial R, aeval a P = algebraMap R A d * x) :
    ∃ D : R, D ≠ 0 ∧ ∀ v : R →+* F, v D ≠ 0 →
      v d ≠ 0 ∧ ((minpoly R a).map v).Separable := by
  let p := minpoly R a
  let b := aeval a (derivative p)
  have hn : b ≠ 0 := primitive_derivative_ne_zero (R := R) a
  obtain ⟨c, hc, x, hx⟩ := (IsIntegral.of_finite R b : IsIntegral R b).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  obtain ⟨Q, hQ⟩ := h x
  have he : aeval a (C (d * c) - Q * derivative p) = 0 := by
    rw [map_sub, aeval_C, map_mul, map_mul, hQ, hx]
    change algebraMap R A d * (b * x) - algebraMap R A d * x * b = 0
    rw [mul_comm b x, mul_assoc, sub_self]
  obtain ⟨H, eH⟩ := minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite R a : IsIntegral R a) he
  have e : H * p + Q * derivative p = C (d * c) := by
    rw [mul_comm H p]
    exact (sub_eq_iff_eq_add.mp eH).symm
  refine ⟨d * c, mul_ne_zero hd hc, fun v hv => ⟨?_, ?_⟩⟩
  · intro h'
    exact hv (by rw [map_mul, h', zero_mul])
  · let k : Polynomial F := C ((v (d * c))⁻¹)
    change (p.map v).Separable
    refine ⟨k * H.map v, k * Q.map v, ?_⟩
    rw [derivative_map, mul_assoc, mul_assoc k (Q.map v), ← mul_add,
      ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e, Polynomial.map_C]
    change C ((v (d * c))⁻¹) * C (v (d * c)) = 1
    rw [← map_mul, inv_mul_cancel₀ hv, map_one]

end QHD.StacksBridge.Analytification
