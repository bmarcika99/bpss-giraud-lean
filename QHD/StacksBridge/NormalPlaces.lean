import QHD.Log.CartierOrders
import StacksFrontier.RingTheory.Serre.Defs

/-! # The scalar extension step for a normal affine

Stacks tag 031T, part (2), at revision 0fda22615cc6. The comparison with a
localization is needed only in the direction from a chart to the height-one
local ring. In particular different charts can detect the same prime. -/

noncomputable section

namespace QHD.StacksBridge
open QHD.Numerical QHD.Log

universe u v w
variable {ι : Type v} {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {A : Atlas P a} {R : Type u} [CommRing R]

/-- Geometric input on the affine coordinate ring, shared by all three
modules. The function field is the same one used by the chart matrices. -/
structure NormalPlaces (U : Places A) (j : R →+* H) : Prop where
  domain : IsDomain R
  noetherian : IsNoetherianRing R
  normal : IsIntegrallyClosed R
  fraction : letI := j.toAlgebra; IsFractionRing R H
  regular : ∀ x : R, ∀ p : U.Point, j x ∈ (U.chart p).R
  detects : ∀ q : PrimeSpectrum R, q.asIdeal.height = 1 →
    ∃ p : U.Point, ∀ y ∈ (U.chart p).R,
      ∃ x s : R, s ∉ q.asIdeal ∧ y = j x * (j s)⁻¹

theorem NormalPlaces.injective {U : Places A} {j : R →+* H}
    (N : NormalPlaces U j) : Function.Injective j := by
  letI : IsDomain R := N.domain
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := N.fraction
  exact IsFractionRing.injective R H

theorem NormalPlaces.scalar {U : Places A} {j : R →+* H}
    (N : NormalPlaces U j) : U.ScalarTest j := by
  letI : IsDomain R := N.domain
  letI : IsNoetherianRing R := N.noetherian
  letI : IsIntegrallyClosed R := N.normal
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := N.fraction
  refine ⟨N.regular,?_⟩
  intro y hy
  have h : y ∈ (⊥ : Subalgebra R H) := by
    rw [← (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
      (R := R) H).2.1]
    refine Algebra.mem_iInf.mpr fun q => Algebra.mem_iInf.mpr fun hq => ?_
    obtain ⟨p,hp⟩ := N.detects q hq
    obtain ⟨x,s,hs,e⟩ := hp y (hy p)
    exact ⟨x,s,hs,e⟩
  exact Algebra.mem_bot.mp h

end QHD.StacksBridge

#print axioms QHD.StacksBridge.NormalPlaces.scalar
