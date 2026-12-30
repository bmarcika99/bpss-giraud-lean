import QHD.Log.GenericMinors

/-! # Exact coordinate pairs at a prime

The ordered minors of a cotangent splitting generate the unit ideal.
If a prescribed equation has primitive differential at a prime, one
may keep it as the first coordinate in a minor outside that prime.
-/

noncomputable section

universe u v w

namespace QHD.Log.Divisorial
open QHD.Numerical QHD.Log.Volume

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    {H : Type w} [Field H] [Algebra K H] {j : R →+* H}

def det (v w : Derivation K R R) (a b : R) : R :=
  v a * w b - w a * v b

theorem primitive [NeZero (2 : K)] [IsDomain R]
    [Module.Finite R (KaehlerDifferential K R)] [Module.Projective R (KaehlerDifferential K R)]
    (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (c : Coordinates K H) (p : Ideal R) (hp : p ≠ ⊤) :
    ∃ (v w : Derivation K R R) (a b : R), det v w a b ∉ p := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  have inj : Function.Injective j := IsFractionRing.injective R H
  obtain ⟨s⟩ := exists_splitting (K := K) (R := R)
  obtain ⟨h,hh⟩ := half K R
  obtain ⟨Δ,hΔ⟩ := lift_fields s fr base
  have h2 : j h + j h = 1 := by rw [← map_add,hh,map_one]
  let I := Fin s.size × Fin s.size
  let d (t : I) := det (s.v t.1) (s.v t.2) (s.z t.1) (s.z t.2)
  have e : (∑ t, h * d t) = 1 := by
    apply inj
    rw [map_sum,map_one]
    refine Eq.trans ?_ (sum_one s Δ hΔ fr base c (j h) h2)
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold d det
    rw [map_mul,map_sub,map_mul,map_mul,← hΔ,← hΔ,← hΔ,← hΔ,
      determinant c (Δ t.1) (Δ t.2)]
    ring
  by_contra! hbad
  apply hp
  apply (Ideal.eq_top_iff_one p).mpr
  rw [← e]
  refine p.sum_mem fun t _ => p.mul_mem_left h ?_
  exact hbad (s.v t.1) (s.v t.2) (s.z t.1) (s.z t.2)

theorem prescribed (p : Ideal R) [p.IsPrime] {x : R}
    (δ : Derivation K R R) (hx : δ x ∉ p) (v w : Derivation K R R)
    (a b : R) (h : det v w a b ∉ p) :
    ∃ (u z : Derivation K R R) (y : R), det u z x y ∉ p := by
  by_contra! bad
  have e : δ x * det v w a b =
      det δ v x a * w b - det δ w x a * v b + δ a * det v w x b := by
    unfold det
    ring
  have hb : δ x * det v w a b ∈ p := by
    rw [e]
    exact p.add_mem (p.sub_mem (p.mul_mem_right _ (bad δ v a))
      (p.mul_mem_right _ (bad δ w a))) (p.mul_mem_left _ (bad v w b))
  exact (Ideal.IsPrime.mem_or_mem (inferInstance : p.IsPrime) hb).elim hx h

namespace Transverse

variable {ι : Type v} {T N : Type u} [AddCommGroup T] [Module R T]
    [AddCommGroup N] [Module R N] {D : AffineNormal ι K R T N}

theorem derivative (h : D.Transverse) (p : Ideal R) (hp : p ≠ ⊤)
    (i : ι) (hi : D.x i ∈ p) : ∃ δ : Derivation K R R, δ (D.x i) ∉ p := by
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ hp
  by_cases e : ∃ k, k ≠ i ∧ D.x k ∈ m
  · obtain ⟨k,hk,hx⟩ := e
    obtain ⟨v,w,he⟩ := h.crossing m hm i k hk (le hi) hx
    by_cases hv : D.jacobian v i ∈ p
    · exact ⟨D.fields w,fun hw => he (m.sub_mem (m.mul_mem_right _ (le hv))
        (m.mul_mem_right _ (le hw)))⟩
    · exact ⟨D.fields v,hv⟩
  · have one (k) (hk : D.x k ∈ m) : k = i := by
      by_contra ne
      exact e ⟨k,ne,hk⟩
    obtain ⟨v,hv⟩ := h.smooth m hm i (le hi) one
    exact ⟨D.fields v,fun hx => hv (le hx)⟩

theorem separate (h : D.Transverse) (p : Ideal R) (hp : p ≠ ⊤) {i k : ι}
    (hi : D.x i ∈ p) (ne : k ≠ i) : ¬ D.x i ∣ D.x k := by
  rintro ⟨r,er⟩
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal _ hp
  have hk : D.x k ∈ m := by
    rw [er]
    exact m.mul_mem_right r (le hi)
  obtain ⟨v,w,hvw⟩ := h.crossing m hm i k ne (le hi) hk
  apply hvw
  change det (D.fields v) (D.fields w) (D.x i) (D.x k) ∈ m
  have e : det (D.fields v) (D.fields w) (D.x i) (D.x k) =
      D.x i * det (D.fields v) (D.fields w) (D.x i) r := by
    rw [er]
    unfold det
    rw [Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  rw [e]
  exact m.mul_mem_right _ (le hi)

end Transverse
end QHD.Log.Divisorial
