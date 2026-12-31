import QHD.Log.AffineAxis

/-! # The normal coefficient at a contracted line

If a scaled lift acts trivially on the line but nontrivially on its
conormal, the leading coefficients of any two pullbacks of the same
order are proportional over the ground field. A rational expression
for the line coordinate rules this out.
-/

noncomputable section

namespace QHD.StacksBridge.TangentLift

open QHD.Log Polynomial

set_option maxHeartbeats 1300000

variable {K A R : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [IsDomain R] {x : R}

/-- The extra factor w permits simultaneous cancellation of the multiplier
in both leading terms. It need not be a unit. -/
theorem proportional (L : AffineAxis K x) (hx : x ≠ 0)
    (π : A →+* R) (constant : ∀ a, ∃ k : K, L.proj (π a) = C k)
    (D : Derivation K A A) (d : Derivation K R R)
    {h c : R} (base : ∀ a, d (π a) = x * h * π (D a))
    (zero : ∀ r, L.proj (d r) = 0) (normal : d x = x * c) (hc : L.proj c ≠ 0)
    (n : ℕ) (w : R) (a b : A) (r s : R)
    (ha : w * π a = x ^ n * r) (hb : w * π b = x ^ n * s) (hs : L.proj s ≠ 0) :
    ∃ k : K, L.proj r = C k * L.proj s := by
  induction n generalizing w a b r s with
  | zero =>
    rw [pow_zero,one_mul] at ha hb
    obtain ⟨u,hu⟩ := constant a
    obtain ⟨v,hv⟩ := constant b
    have hv0 : v ≠ 0 := by
      intro he
      apply hs
      rw [← hb,map_mul,hv,he,map_zero,mul_zero]
    refine ⟨u / v,?_⟩
    rw [← ha,← hb,map_mul,map_mul,hu,hv,mul_left_comm (C (u/v)),← map_mul,
      div_mul_cancel₀ _ hv0]
  | succ n ih =>
    by_cases hw : L.proj w = 0
    · obtain ⟨t,ht⟩ := (L.kernel w).mp hw
      rw [ht,mul_assoc,pow_succ',mul_assoc] at ha hb
      exact ih t a b r s (mul_left_cancel₀ hx ha) (mul_left_cancel₀ hx hb) hs
    let F (t : R) := w * (d t + ((n+1 : ℕ) : R) * c * t) - d w * t
    let m := L.proj w * (((n+1 : ℕ) : Polynomial K) * L.proj c)
    have hm : m ≠ 0 := mul_ne_zero hw (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hc)
    have lead (t : R) : L.proj (F t) = m * L.proj t := by
      simp only [F,m,map_sub,map_mul,map_add,map_natCast,zero,zero_add,zero_mul,sub_zero]
      ring
    have lower (z : A) (t : R) (ht : w * π z = x ^ (n+1) * t) :
        w ^ 2 * h * π (D z) = x ^ n * F t := by
      have e := congrArg d ht
      rw [d.leibniz,d.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
        d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,Nat.add_sub_cancel,normal,base] at e
      apply mul_left_cancel₀ hx
      unfold F
      rw [pow_succ] at e ht
      linear_combination w * e - d w * ht
    obtain ⟨k,hk⟩ := ih (w ^ 2 * h) (D a) (D b) (F r) (F s)
      (lower a r ha) (lower b s hb) (by rw [lead]; exact mul_ne_zero hm hs)
    rw [lead,lead,mul_left_comm (C k)] at hk
    exact ⟨k,mul_left_cancel₀ hm hk⟩

/-- In a birational chart the lifted line coordinate is a quotient of
pullbacks. Krull intersection gives a finite order for its denominator. -/
theorem normal_zero [IsNoetherianRing R] (L : AffineAxis K x) (hx : x ≠ 0)
    (π : A →+* R) (constant : ∀ a, ∃ k : K, L.proj (π a) = C k)
    (coord : ∃ a b, π b ≠ 0 ∧ π a = π b * L.z)
    (D : Derivation K A A) (d : Derivation K R R)
    {h c : R} (base : ∀ a, d (π a) = x * h * π (D a))
    (log : d x = x * c) (tangent : L.proj (d L.z) = 0) : x ∣ c := by
  apply (L.kernel _).mp
  by_contra hc
  have zero (r : R) : L.proj (d r) = 0 := by
    rw [L.chain d ⟨c,log⟩,tangent,zero_mul]
  obtain ⟨a,b,hb,hab⟩ := coord
  have div (n : ℕ) : x ^ n ∣ π b := by
    induction n with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      obtain ⟨s,hs⟩ := ih
      have hz : L.proj s = 0 := by
        by_contra hn
        obtain ⟨k,hk⟩ := proportional L hx π constant D d base zero log hc n 1 a b
          (s * L.z) s (by rw [one_mul,hab,hs,mul_assoc]) (by rw [one_mul,hs]) hn
        rw [map_mul,L.coord,mul_comm (C k)] at hk
        have he : (X : Polynomial K) = C k := mul_left_cancel₀ hn hk
        have bad := congrArg (fun p : Polynomial K => p.coeff 1) he
        simp at bad
      obtain ⟨t,ht⟩ := (L.kernel s).mp hz
      exact ⟨t,by rw [hs,ht,pow_succ,mul_assoc]⟩
  have proper : Ideal.span {x} ≠ (⊤ : Ideal R) := by
    intro ht
    have hm : (1 : R) ∈ Ideal.span {x} := by rw [ht]; exact Submodule.mem_top
    exact one_ne_zero ((map_one L.proj).symm.trans ((L.kernel 1).mpr
      (Ideal.mem_span_singleton.mp hm)))
  have allmem : π b ∈ ⨅ n : ℕ, (Ideal.span {x} : Ideal R) ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    rw [Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr (div n)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ proper] at allmem
  exact hb (Ideal.mem_bot.mp allmem)

/-- Divide the whole derivation after its tangent coefficient has vanished. -/
theorem divide (L : AffineAxis K x) (hx : x ≠ 0) (d : Derivation K R R)
    (log : x ∣ d x) (tangent : L.proj (d L.z) = 0) :
    ∃ e : Derivation K R R, ∀ t, d t = x * e t := by
  have ex (t : R) : ∃ y, d t = x * y := by
    apply (L.kernel _).mp
    rw [L.chain d log,tangent,zero_mul]
  choose e he using ex
  let l : R →ₗ[K] R := {
    toFun := e
    map_add' := by
      intro a b
      apply mul_left_cancel₀ hx
      rw [mul_add,← he,← he,← he,map_add]
    map_smul' := by
      intro k a
      change e (k • a) = k • e a
      apply mul_left_cancel₀ hx
      rw [Algebra.smul_def k (e a),mul_left_comm x,← he,← he,d.map_smul,Algebra.smul_def] }
  have leib (a b : R) : l (a*b) = a • l b + b • l a := by
    change e (a*b) = a * e b + b * e a
    apply mul_left_cancel₀ hx
    rw [mul_add,mul_left_comm x a,mul_left_comm x b,← he,← he,← he,d.leibniz,
      smul_eq_mul,smul_eq_mul]
  exact ⟨Derivation.mk' l leib,he⟩

end QHD.StacksBridge.TangentLift
