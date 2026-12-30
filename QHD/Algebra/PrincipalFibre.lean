import Mathlib.RingTheory.Ideal.UFD
import Mathlib.Tactic

/-! # Factoriality along a principal subscheme

Suppose R is a Noetherian domain and R/(x) is a PID. For each height-one
prime I we find a single a in I and a multiplier r congruent to 1 modulo
x with rI contained in (a). This gives a generator for I at every prime
specializing to V(x). The equation x may even be zero.
-/

namespace QHD.PrincipalFibre

set_option maxHeartbeats 600000

variable {R S : Type*} [CommRing R] [CommRing S] [IsPrincipalIdealRing S]
    (φ : R →+* S) (onto : Function.Surjective φ) {x : R}
    (ker : ∀ t, φ t = 0 ↔ x ∣ t)

include onto ker in
private theorem lift_generator (I : Ideal R) [I.IsPrime] (off : ¬ (x ≠ 0 ∧ x ∈ I)) :
    ∃ a ∈ I, I ≤ Ideal.span {a} ⊔ Ideal.span {x} • (I : Submodule R R) := by
  obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal (I.map φ)
  have eg : I.map φ = Ideal.span {g} := hg
  have hmem : g ∈ I.map φ := by
    rw [eg]
    exact Ideal.mem_span_singleton.mpr (dvd_refl _)
  obtain ⟨a, ha, ea⟩ := (Ideal.mem_map_iff_of_surjective φ onto).mp hmem
  refine ⟨a, ha, ?_⟩
  intro t ht
  have he : φ a ∣ φ t := by
    rw [ea]
    apply Ideal.mem_span_singleton.mp
    rw [← eg]
    exact Ideal.mem_map_of_mem φ ht
  obtain ⟨d, hd⟩ := he
  obtain ⟨b, rfl⟩ := onto d
  have hdiv : x ∣ t - a * b := (ker _).mp (by rw [map_sub, map_mul, hd, sub_self])
  refine Submodule.mem_sup.mpr ⟨a * b, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
    t - a * b, ?_, by abel⟩
  obtain ⟨w, hw⟩ := hdiv
  rw [hw]
  by_cases hx : x = 0
  · rw [hx, zero_mul]
    exact Submodule.zero_mem _
  have hwI : x * w ∈ I := by
    rw [← hw]
    exact I.sub_mem ht (I.mul_mem_right b ha)
  have h : w ∈ I :=
    ((inferInstance : I.IsPrime).mem_or_mem hwI).resolve_left (fun h => off ⟨hx, h⟩)
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_refl x)) h

variable [IsDomain R] [IsNoetherianRing R] [IsDomain S]

include onto ker in
/-- A generator of a height-one prime on a neighbourhood of the whole fibre. -/
theorem principal_near (I : Ideal R) [I.IsPrime] (h1 : I.height = 1) :
    ∃ a ∈ I, ∃ r : R, r - 1 ∈ Ideal.span {x} ∧ ∀ t ∈ I, r * t ∈ Ideal.span {a} := by
  by_cases h : x ≠ 0 ∧ x ∈ I
  · have hx : Prime x := by
      refine ⟨h.1, fun u => (inferInstance : I.IsPrime).ne_top
        (I.eq_top_of_isUnit_mem h.2 u), ?_⟩
      intro a b hab
      have e := (ker _).mpr hab
      rw [map_mul, mul_eq_zero] at e
      exact e.imp (ker a).mp (ker b).mp
    have e := I.eq_span_singleton_of_height_eq_one h1 h.2 hx
    refine ⟨x, h.2, 1, by simp, ?_⟩
    intro t ht
    rw [one_mul, ← e]
    exact ht
  obtain ⟨a, ha, hle⟩ := lift_generator φ onto ker I h
  obtain ⟨r, hr, hmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := Ideal.span {x}) (N := Ideal.span {a}) (N' := I) (P := I)
    (IsNoetherian.noetherian I) le_rfl hle
  exact ⟨a, ha, r, hr, fun t ht => hmul (Submodule.smul_mem_pointwise_smul t r I ht)⟩

include onto ker in
/-- The localization at any generalization of a point of V(x) is factorial. -/
theorem factorial (p q : Ideal R) [p.IsPrime] [q.IsPrime] (hpq : p ≤ q) (hx : x ∈ q)
    (B : Type*) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Algebra R B] [IsLocalization.AtPrime B p] : UniqueFactorizationMonoid B := by
  apply UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
  intro J hJ h1
  let I := J.under R
  letI : I.IsPrime := Ideal.comap_isPrime (algebraMap R B) J
  have hI : I.height = 1 := (IsLocalization.height_under p.primeCompl J).trans h1
  obtain ⟨a, ha, r, hr, hmul⟩ := principal_near φ onto ker I hI
  have hrp : r ∉ p := by
    intro h
    have he : r - 1 ∈ q := (q.span_singleton_le_iff_mem.mpr hx) hr
    apply (inferInstance : q.IsPrime).one_notMem
    simpa only [sub_sub_cancel] using q.sub_mem (hpq h) he
  have hu := (IsLocalization.AtPrime.isUnit_to_map_iff B p r).mpr hrp
  have hma : algebraMap R B a ∈ J := ha
  have e : J = Ideal.span {algebraMap R B a} := by
    refine le_antisymm ?_ (J.span_singleton_le_iff_mem.mpr hma)
    rw [← IsLocalization.map_under p.primeCompl B J]
    apply Ideal.map_le_iff_le_comap.mpr
    intro t ht
    change algebraMap R B t ∈ Ideal.span {algebraMap R B a}
    apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
    rw [← map_mul, Ideal.mem_span_singleton]
    exact map_dvd (algebraMap R B) (Ideal.mem_span_singleton.mp (hmul t ht))
  exact ⟨_, e⟩

end QHD.PrincipalFibre

#print axioms QHD.PrincipalFibre.principal_near
#print axioms QHD.PrincipalFibre.factorial
