import QHD.Log.LocalCotangent
import QHD.Log.IntegralLogRows

/-! # The place of a prime inside a common function field

Realize the localization as a subalgebra and obtain the two fraction
tests. For a principal component the Cartier splitting has one column.
-/

noncomputable section

universe u v w

namespace QHD.Log.Divisorial
open QHD.Numerical QHD.Log.Volume

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {K R : Type u} [Field K] [CommRing R]
    {H : Type w} [Field H] [Algebra K H] {j : R →+* H}
    {S : Subalgebra K H} {p : Ideal R}

namespace AtPrime

theorem of_localization (p : Ideal R) [p.IsPrime] (B : Type*) [CommRing B]
    [Algebra R B] [IsLocalization.AtPrime B p]
    (φ : B →+* H) (inj : Function.Injective φ)
    (comm : ∀ t : R, φ (algebraMap R B t) = j t)
    (mem : ∀ z, z ∈ S ↔ ∃ b, φ b = z) : AtPrime j p S where
  regular a := (mem _).mpr ⟨_,comm a⟩
  units a := by
    have e : IsUnit (algebraMap R B a) ↔ a ∉ p :=
      IsLocalization.AtPrime.isUnit_to_map_iff B p a
    rw [← e,isUnit_iff_exists_inv]
    constructor
    · rintro ⟨na,hi⟩
      obtain ⟨b,hb⟩ := (mem _).mp hi
      refine ⟨b,inj ?_⟩
      rw [map_mul,comm,hb,mul_inv_cancel₀ na,map_one]
    · rintro ⟨b,hb⟩
      have u : j a * φ b = 1 := by rw [← comm,← map_mul,hb,map_one]
      have na := left_ne_zero_of_mul_eq_one u
      exact ⟨na,(mem _).mpr ⟨b,mul_left_cancel₀ na (u.trans (mul_inv_cancel₀ na).symm)⟩⟩
  fractions z hz := by
    obtain ⟨b,rfl⟩ := (mem _).mp hz
    obtain ⟨⟨a,t⟩,ht⟩ := IsLocalization.surj p.primeCompl b
    change b * algebraMap R B t.val = algebraMap R B a at ht
    refine ⟨a,t.val,t.property,?_⟩
    rw [← comm,← comm,← map_mul,ht]

variable (A : AtPrime j p S)
include A

theorem detects (z : H) (hz : z ∈ S) :
    ∃ a b : R, b ∉ p ∧ z = j a * (j b)⁻¹ := by
  obtain ⟨a,b,hb,e⟩ := A.fractions z hz
  refine ⟨a,b,hb,?_⟩
  rw [e,mul_assoc,mul_inv_cancel₀ ((A.units b).mpr hb).1,mul_one]

theorem localValues {P : Plane K H} (C : Chart P) (h : C.R = S) :
    C.LocalValues j := by
  intro z hz
  rw [h] at hz
  obtain ⟨a,b,hb,e⟩ := A.fractions z hz
  obtain ⟨ne,hi⟩ := (A.units b).mpr hb
  exact ⟨a,b,ne,h.symm ▸ hi,e⟩

end AtPrime

variable {ι : Type v} [DecidableEq ι] [Algebra ℚ K] {P : Plane K H}
    {a : RCycle ι} {B : Atlas P a} {U : Places B}

def cartier (i : ι) (I : Ideal R) (x : R) (eq : ∀ t, t ∈ I ↔ x ∣ t) (nx : j x ≠ 0)
    (reg : ∀ t, ∀ q : U.Point, j t ∈ (U.chart q).R)
    (scale : ∀ q : U.Point, U.factor (basisCycle i) q * j x ∈ (U.chart q).R ∧
      (U.factor (basisCycle i) q * j x)⁻¹ ∈ (U.chart q).R) :
    U.Cartier j i I where
  size := 1
  gen _ := x
  dual _ := (j x)⁻¹
  mem _ := (eq _).mpr (dvd_refl _)
  unit := by simp [nx]
  vanishing t ht q := by
    obtain ⟨r,rfl⟩ := (eq t).mp ht
    rw [map_mul,← mul_assoc]
    exact (U.chart q).R.mul_mem (scale q).1 (reg r q)
  poles _ q := by
    simpa only [mul_inv_rev,mul_comm] using (scale q).2

end QHD.Log.Divisorial
