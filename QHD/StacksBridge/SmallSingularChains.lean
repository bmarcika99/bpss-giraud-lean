import QHD.StacksBridge.SingularCoefficients
import QHD.StacksBridge.CochainQuotient
import Mathlib.Topology.Category.TopCat.Opens

/-! # Small singular chains and the passage to germs

An iterate of subdivision only has to be small on one chain at a time.
A locally zero cocycle therefore vanishes on chains with small boundary.
Factoring it through the boundary modulo small chains produces a
locally zero primitive for the very same cover.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace QHD.Deformation.RationalHomology

variable (V : TopCat.{0})

abbrev boundaryQ (i : ℤ) := ((chains V).d i (i-1)).hom

abbrev includedChains (U : Opens V) (i : ℤ) :=
  (HomologicalComplex.extendMap (singularQ.map U.inclusion')
    ComplexShape.embeddingUpNat.op).f i

/-- Rational span of the images of singular chains on members of the cover. -/
def small (U : V → Opens V) (i : ℤ) : Submodule ℚ ((chains V).X i) :=
  ⨆ x : V, LinearMap.range (includedChains V (U x) i).hom

/-- The properties of barycentric subdivision needed below. No
uniform bound on the number of subdivisions is required. -/
def Subdivision : Prop :=
  ∃ (s : chains V ⟶ chains V)
    (b : ∀ i : ℤ, (chains V).X i →ₗ[ℚ] (chains V).X (i+1))
    (h : ∀ i : ℤ, (chains V).X (i-1) →ₗ[ℚ] (chains V).X i),
    (∀ i (z : (chains V).X i), z - s.f i z =
      (chains V).d (i+1) i (b i z) + h i (boundaryQ V i z)) ∧
    ∀ U : V → Opens V, (∀ x, x ∈ U x) → ∀ i : ℤ,
      (∀ z ∈ small V U i, s.f i z ∈ small V U i) ∧
      (∀ z ∈ small V U (i-1), h i z ∈ small V U i) ∧
      ∀ z : (chains V).X i, ∃ m : ℕ, (s.f i)^[m] z ∈ small V U i

variable {L : Type u} [Field L] [CharZero L]

theorem kills_of_small_boundary (hs : Subdivision V) (U : V → Opens V) (hu : ∀ x, x ∈ U x)
    (i : ℤ) (φ : (chains V).X i →ₗ[ℚ] L) (hz : small V U i ≤ LinearMap.ker φ)
    (hc : ∀ w, φ ((chains V).d (i+1) i w) = 0)
    (z : (chains V).X i) (h : boundaryQ V i z ∈ small V U (i-1)) : φ z = 0 := by
  obtain ⟨s, b, H, he, hs'⟩ := hs
  obtain ⟨m, hm⟩ := (hs' U hu i).2.2 z
  induction m generalizing z with
  | zero => exact hz hm
  | succ m ih =>
    rw [Function.iterate_succ_apply] at hm
    have comm : boundaryQ V i (s.f i z) = s.f (i-1) (boundaryQ V i z) :=
      congrArg (fun f : (chains V).X i ⟶ (chains V).X (i-1) => f z) (s.comm i (i-1))
    have step : boundaryQ V i (s.f i z) ∈ small V U (i-1) := by
      rw [comm]
      exact (hs' U hu (i-1)).1 _ h
    have hz' : φ (s.f i z) = 0 := ih _ step hm
    have hH : φ (H i (boundaryQ V i z)) = 0 := hz ((hs' U hu i).2.1 _ h)
    have a := congrArg φ (he i z)
    rw [map_sub, map_add, hc, hH, hz', sub_zero, add_zero] at a
    exact a

/-- The kernel of the map to germs consists of cochains that vanish
on the small chains for some open neighbourhood of each point. -/
def GermKernel {B : CochainComplex (ModuleCat.{u} L) ℤ} (π : cochains L V ⟶ B) : Prop :=
  ∀ (i : ℤ) (φ : (chains V).X i →ₗ[ℚ] L), π.f i φ = 0 ↔
    ∃ U : V → Opens V, (∀ x, x ∈ U x) ∧ small V U i ≤ LinearMap.ker φ

theorem germ_primitives (hs : Subdivision V) {B : CochainComplex (ModuleCat.{u} L) ℤ}
    (π : cochains L V ⟶ B) (hg : GermKernel V π) : KernelPrimitives π := by
  intro i φ hφ hc
  obtain ⟨U, hu, hz⟩ := (hg i φ).mp hφ
  let W := small V U (i-1)
  let d := W.mkQ.comp (boundaryQ V i)
  have hc' : (φ : (chains V).X i →ₗ[ℚ] L).comp ((chains V).d (i+1) i).hom = 0 := hc
  have hd : LinearMap.ker d ≤ LinearMap.ker (φ : (chains V).X i →ₗ[ℚ] L) := by
    intro z h
    have h' : W.mkQ (boundaryQ V i z) = 0 := h
    exact kills_of_small_boundary V hs U hu i φ hz (LinearMap.congr_fun hc') z
      ((Submodule.Quotient.mk_eq_zero W).mp h')
  obtain ⟨ψ, hψ⟩ := through_range L d φ hd
  refine ⟨ψ.comp W.mkQ, (hg (i-1) _).mpr ⟨U, hu, ?_⟩, hψ⟩
  intro z hz'
  change ψ (W.mkQ z) = 0
  have h : W.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hz'
  rw [h, map_zero]

def germEquiv (hs : Subdivision V) {B : CochainComplex (ModuleCat.{u} L) ℤ}
    (π : cochains L V ⟶ B) (onto : ∀ i, Function.Surjective (π.f i))
    (hg : GermKernel V π) (n : ℤ) :
    (cochains L V).homology n ≃ₗ[L] B.homology n :=
  quotientEquiv π onto (germ_primitives V hs π hg) n

end QHD.StacksBridge.HodgeComparison
