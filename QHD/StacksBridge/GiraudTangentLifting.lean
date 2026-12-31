import QHD.StacksBridge.GiraudNormalCoefficient
import QHD.StacksBridge.GiraudRationalDerivation
import QHD.StacksBridge.GiraudTangentPeeling
import QHD.StacksBridge.EquationProduct
import QHD.Numerical.CycleEuler
import QHD.Log.LaurentDegree

/-! # Birational lifting in the two marked charts

Keep the multiplier on the base action. The derivations themselves are
regular and logarithmic throughout the induction. In the last step the
multiplier is one on both charts.
-/

noncomputable section

namespace QHD.StacksBridge.TangentLift

open QHD.Numerical QHD.Log

set_option maxHeartbeats 1500000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A R : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {T N : Type*} [AddCommGroup T] [Module R T]
    [AddCommGroup N] [Module R N]

/-- Every homomorphism from a local ring to the affine line ring lands
in the constants, since either a or 1-a is a unit. -/
theorem contracted [IsLocalRing A] (π : A →+* Polynomial K) (a : A) :
    ∃ k : K, π a = Polynomial.C k := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h|h
  · obtain ⟨k,_,e⟩ := Polynomial.isUnit_iff.mp (h.map π)
    exact ⟨k,e.symm⟩
  · obtain ⟨k,_,e⟩ := Polynomial.isUnit_iff.mp (h.map π)
    exact ⟨1-k,by rw [map_sub,map_one,e,map_sub,map_one,sub_sub_cancel]⟩

def Scaled (π : A →+* R) (D : Derivation K A A) (x : ι → R)
    (B : ICycle ι) (d : Derivation K R R) : Prop :=
  (∀ i, x i ∣ d (x i)) ∧ ∀ a, d (π a) = equationProduct x B * π (D a)

theorem initial [IsDomain R] (π : A →+* R) (inj : Function.Injective π)
    (frac : Fractions π) (scalar : ∀ k : K, π (algebraMap K A k) = algebraMap K R k)
    (ft : π.FiniteType) (x : ι → R)
    (away : ∀ p : Ideal R, p.IsPrime → (∏ i, x i) ∉ p → ∀ z : R,
      ∃ a b, π b ∉ p ∧ π a = π b * z)
    (D : Derivation K A A) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → ∃ d, Scaled π D x (fun _ => (m : ℤ)) d := by
  let g := ∏ i, x i
  obtain ⟨n,d,hd⟩ := clear_poles π inj frac scalar ft g away D
  refine ⟨n+1,?_⟩
  intro m hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨g ^ (k+1) • d,?_,?_⟩
  · intro i
    change x i ∣ g ^ (k+1) * d (x i)
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem x (Finset.mem_univ i)) _) _
  · intro a
    have e : equationProduct x (fun _ => (m : ℤ)) = g ^ m := by
      simp only [equationProduct,Int.toNat_natCast,g,Finset.prod_pow]
    change g ^ (k+1) * d (π a) = _
    rw [hd,e,← mul_assoc,← pow_add,show k+1+n=m by omega]

/-- A zero tangent symbol removes the whole logarithmic pole. -/
theorem lower [IsLocalRing A] [IsDomain R] [IsNoetherianRing R]
    {π : A →+* R} (frac : Fractions π) {D : Derivation K A A}
    {U : AffineNormal ι K R T N} (snc : U.Transverse)
    (L : ∀ i, AffineAxis K (U.x i)) {B : ICycle ι} {d : Derivation K R R}
    (lift : Scaled π D U.x B d) (i : ι) (hx : U.x i ≠ 0)
    (hB : 0 ≤ B) (hi : 0 < B i) (hz : (L i).proj (d (L i).z) = 0) :
    ∃ e, Scaled π D U.x (B - basisCycle i) e := by
  have prod := OpenCech.AffineRingData.product_step U.x (B - basisCycle i) i
    (sub_basis_nonneg hB hi)
  rw [bump_sub_basis] at prod
  have base (a : A) : d (π a) =
      U.x i * equationProduct U.x (B - basisCycle i) * π (D a) := by
    rw [lift.2,prod]
  obtain ⟨e,he⟩ := divide (L i) hx d (lift.1 i) hz
  refine ⟨e,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      exact normal_zero (L i) hx π (contracted ((L i).proj.toRingHom.comp π))
        (frac (L i).z) D d base (he _) hz
    · have hne : (L j).proj (U.x i) ≠ 0 := by
        intro h
        have h0 : (L j).point 0 (U.x i) = 0 := by
          rw [AffineAxis.point_apply,h,Polynomial.eval_zero]
        have hn := (L j).simple snc (fun hji => hj hji.symm) h0
        simp [h] at hn
      have h := ((L j).kernel _).mpr (lift.1 j)
      rw [he,map_mul] at h
      exact ((L j).kernel _).mp ((mul_eq_zero.mp h).resolve_left hne)
  · intro a
    apply mul_left_cancel₀ hx
    rw [← he,base,mul_assoc]

open LaurentPolynomial

/-- Differentiate zw = 1 on the Laurent quotient. The sign of the
degree is fixed by the transition from the left equation to the right. -/
theorem tangent_transition {p q : Polynomial K} {c : K} {l : ℤ} (hc : c ≠ 0)
    (eq : LaurentPolynomial.T 1 * invert q.toLaurent + LaurentPolynomial.T (-1) * (C c * LaurentPolynomial.T (-l) * p.toLaurent) = 0) :
    AtInfinity (l+2) p ∧ (p = 0 → q = 0) := by
  have inv : C (c⁻¹) * LaurentPolynomial.T (l+1) * (LaurentPolynomial.T (-1) * (C c * LaurentPolynomial.T (-l))) =
      (1 : LaurentPolynomial K) := by
    calc
      _ = C (c⁻¹) * C c * (LaurentPolynomial.T (l+1) * LaurentPolynomial.T (-1) * LaurentPolynomial.T (-l)) := by ring
      _ = 1 := by rw [← map_mul,inv_mul_cancel₀ hc,map_one,← T_add,← T_add,
        show l+1 + -1 + -l = 0 by ring,T_zero,one_mul]
  constructor
  · apply laurent_glue (q := q) (c := -(c⁻¹))
    rw [map_neg,show l+2 = (l+1)+1 by ring,T_add]
    linear_combination C (c⁻¹) * LaurentPolynomial.T (l+1) * eq - p.toLaurent * inv
  · intro h
    rw [h,map_zero,mul_zero,mul_zero,add_zero] at eq
    apply Polynomial.toLaurent_injective
    apply (invert (R := K)).injective
    rw [map_zero,map_zero]
    exact (mul_eq_zero.mp eq).resolve_left (isUnit_T 1).ne_zero

variable {S T' N' : Type*} [CommRing S] [Algebra K S]
    [AddCommGroup T'] [Module S T'] [AddCommGroup N'] [Module S N']
    [IsLocalRing A] [IsDomain R] [IsDomain S] [IsNoetherianRing R] [IsNoetherianRing S]

/-- Once the two chart actions are compared on their overlap, every
derivation of the base has an unscaled logarithmic lift on each chart. -/
theorem lift_pair (hc : M.CutConnected) (hd : ∀ i, M.entry i i ≤ -2)
    (hs : ∃ i, M.entry i i < -2) (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    {π : A →+* R} {σ : A →+* S} (fr : Fractions π) (fs : Fractions σ)
    {U : AffineNormal ι K R T N} {V : AffineNormal ι K S T' N'}
    (hu : U.Transverse) (hv : V.Transverse) (xu : ∀ i, U.x i ≠ 0) (xv : ∀ i, V.x i ≠ 0)
    {L : ∀ i, AffineAxis K (U.x i)} (J : ∀ i, AffineAxis K (V.x i)) (m : AxisMarks M U L)
    (D : Derivation K A A)
    (left : ∃ n : ℕ, ∀ t : ℕ, n ≤ t → ∃ d, Scaled π D U.x (fun _ => (t : ℤ)) d)
    (right : ∃ n : ℕ, ∀ t : ℕ, n ≤ t → ∃ d, Scaled σ D V.x (fun _ => (t : ℤ)) d)
    (glue : ∀ B, 0 ≤ B → ∀ d e, Scaled π D U.x B d → Scaled σ D V.x B e → ∀ i,
      AtInfinity (M.irow B i + 2) ((L i).proj (d (L i).z)) ∧
        ((L i).proj (d (L i).z) = 0 → (J i).proj (e (J i).z) = 0)) :
    (∃ d, Scaled π D U.x 0 d) ∧ (∃ e, Scaled σ D V.x 0 e) := by
  obtain ⟨r,hr⟩ := left
  obtain ⟨s,hs'⟩ := right
  refine remove_poles hc hd hs
    (fun B => (∃ d, Scaled π D U.x B d) ∧ (∃ e, Scaled σ D V.x B e))
    ?_ (fun _ => (↑(max r s) : ℤ)) (fun _ => Int.ofNat_nonneg _)
      ⟨hr _ (le_max_left _ _),hs' _ (le_max_right _ _)⟩
  rintro B i hB hi deg ⟨⟨d,h⟩,⟨e,k⟩⟩
  obtain ⟨bound,transfer⟩ := glue B hB d e h k i
  have hz := tangent_zero m hu simple d h.1 i bound deg
  exact ⟨lower fr hu L h i (xu i) hB hi hz,lower fs hv J k i (xv i) hB hi (transfer hz)⟩

end QHD.StacksBridge.TangentLift
