import QHD.Log.RationalPower

/-! # The fractional ideal of the inverse canonical line

The minors generate the dual of the two-forms. At a prime choose an
exact wedge on which a minor is a unit. Its Jacobian generates the
ordinary canonical module there.
-/

noncomputable section

universe u v w

namespace QHD.Log.Pluri
open QHD.Numerical QHD.Log.Divisorial

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

variable {K R : Type u} [Field K] [CommRing R] {H : Type w} [Field H] [Algebra K H]
    {j : R →+* H} {p : Ideal R} {S : Subalgebra K H}

open QHD.Log.Volume

variable [Algebra K R] [CharZero K] [IsDomain R]
    [Module.Finite R (KaehlerDifferential K R)] [Module.Projective R (KaehlerDifferential K R)]
    (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (c : Coordinates K H)

def atForm (z : TwoForms K R) : Bivectors K R →ₗ[R] R where
  toFun g := g z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include fr base in
theorem bivector :
    ∃ B : Value j (Bivectors K R), ∀ (g : Bivectors K R) (a b : R),
      j (g (differentials K a b)) = B.val g * jacobian c (j a) (j b) := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  have inj : Function.Injective j := IsFractionRing.injective R H
  obtain ⟨s⟩ := exists_splitting (K := K) (R := R)
  obtain ⟨h,hh⟩ := half K R
  obtain ⟨Δ,hΔ⟩ := lift_fields s fr base
  let I := Fin s.size × Fin s.size
  let coeff (t : I) (g : Bivectors K R) := h * g (differentials K (s.z t.1) (s.z t.2))
  let v : Bivectors K R →+ H := {
    toFun g := ∑ t : I, j (coeff t g) * area c (Δ t.1) (Δ t.2)
    map_zero' := by simp [coeff]
    map_add' := by
      intro g k
      simp only [coeff,LinearMap.add_apply,mul_add,map_add,add_mul,Finset.sum_add_distrib] }
  have eq (g : Bivectors K R) (a b : R) :
      j (g (differentials K a b)) = v g * jacobian c (j a) (j b) := by
    have e := congrArg (atForm (differentials K a b)) (reconstruction s h hh g)
    rw [map_sum] at e
    change (∑ t : I, atForm (differentials K a b) (coeff t g • minor s t)) =
      g (differentials K a b) at e
    change _ = (∑ t : I, j (coeff t g) * area c (Δ t.1) (Δ t.2)) * _
    rw [← e,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul,smul_eq_mul,map_mul,mul_assoc]
    change j (coeff t g) * j (minor s t (differentials K a b)) = _
    apply congrArg (fun z => j (coeff t g) * z)
    rw [minor_differentials,map_sub,map_mul,map_mul,← hΔ,← hΔ,← hΔ,← hΔ,determinant c]
  refine ⟨⟨v,?_,?_⟩,eq⟩
  · intro r g
    apply detect fr base c
    intro a b
    rw [← eq,LinearMap.smul_apply,smul_eq_mul,map_mul,eq,mul_assoc]
  · intro g k he
    have agrees (a b : R) : g (differentials K a b) = k (differentials K a b) := by
      apply inj
      rw [eq,eq,he]
    rw [← reconstruction s h hh g,← reconstruction s h hh k]
    simp only [agrees]

def wedgeDual (v w : Derivation K R R) : Bivectors K R :=
  exteriorPower.alternatingMapToDual R (KaehlerDifferential K R) 2
    ![v.liftKaehlerDifferential,w.liftKaehlerDifferential]

theorem wedgeDual_apply (v w : Derivation K R R) (a b : R) :
    wedgeDual v w (differentials K a b) = det v w a b := by
  unfold wedgeDual QHD.Log.Volume.differentials QHD.Log.Volume.wedge
  rw [exteriorPower.alternatingMapToDual_apply_ιMulti,Matrix.det_fin_two]
  change v.liftKaehlerDifferential (KaehlerDifferential.D K R a) *
      w.liftKaehlerDifferential (KaehlerDifferential.D K R b) -
    w.liftKaehlerDifferential (KaehlerDifferential.D K R a) *
      v.liftKaehlerDifferential (KaehlerDifferential.D K R b) = _
  simp only [Derivation.liftKaehlerDifferential_comp_D,det]

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    [Algebra ℚ K]

include fr base in
theorem bivector_local [p.IsPrime] (loc : AtPrime j p S) (d : PowerData K H M)
    (B : Value j (Bivectors K R)) (eq : ∀ (g : Bivectors K R) (a b : R),
      j (g (differentials K a b)) = B.val g * jacobian d.coordinates (j a) (j b)) :
    ∃ z : H, z ≠ 0 ∧ canonical d.coordinates S = Submodule.span S {z} ∧ B.Local p S z⁻¹ := by
  obtain ⟨v,w,a,b,h⟩ := primitive fr base d.coordinates p (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨t,ht,ha,hb⟩ := loc.parameters fr base d.coordinates v w a b h
  let r := t.basis.jac d.plane
  have nr : r ≠ 0 := t.basis.jac_ne d.plane
  refine ⟨r⁻¹,inv_ne_zero nr,?_,wedgeDual v w,atForm (differentials K a b),?_,?_⟩
  · subst S
    exact canonical_generator d t
  · change wedgeDual v w (differentials K a b) ∉ p
    rwa [wedgeDual_apply]
  · have e := eq (wedgeDual v w) a b
    rw [wedgeDual_apply] at e
    have hi : r * jacobian d.coordinates (j a) (j b) = 1 := by
      rw [← ha,← hb]
      exact t.basis.jac_inverse d.plane
    have he : B.val (wedgeDual v w) = j (det v w a b) * r := by
      rw [e,mul_assoc,mul_comm (jacobian _ _ _),hi,mul_one]
    obtain ⟨n,u⟩ := (loc.units _).mpr h
    have hr := (SameOrder.unit n (loc.regular _) u).mul (SameOrder.refl S nr)
    rw [one_mul] at hr
    rw [he,inv_inv]
    exact hr

end QHD.Log.Pluri
