import QHD.StacksBridge.FieldSequences
import QHD.StacksBridge.CycleIdealIndex
import QHD.Geometry.CycleDimensions

/-! A realization of CycleDimensions by derived cohomology. The layer
finiteness used here will follow from the two line bundles and the
normal/tangent exact sequence. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {A K : Type u} [CommRing A] [Field K] {X : Scheme.{u}}

structure ExceptionalFamily [IsLocalRing A] (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) : Prop where
  proj : HasProjectiveEmbedding A X
  closed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1
  away : ∀ q : PrimeSpectrum A, q ≠ IsLocalRing.closedPoint A →
    topologicalKrullDim (f.fiber q) ≤ ((0 : ℕ) : WithBot ℕ∞)
  support : ((∏ i, E i).support : Set X) = f.base ⁻¹' {IsLocalRing.closedPoint A}

variable (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)
variable (F : X.Modules)

theorem ideal_add_effective {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    integralCycleIdeal E (B + D) = integralCycleIdeal E D * integralCycleIdeal E B := by
  have he : (fun i => ((B + D) i).toNat) = fun i => (D i).toNat + (B i).toNat := by
    funext i
    have a : 0 ≤ B i := hB i
    have b : 0 ≤ D i := hD i
    simp only [Pi.add_apply]
    omega
  unfold integralCycleIdeal
  rw [he, cycleIdeal_add]

def uniformCycle (ι : Type v) (n : ℕ) : ICycle ι := fun _ => n

theorem uniform_nonneg (n : ℕ) : 0 ≤ uniformCycle ι n := fun _ => Int.ofNat_nonneg _

theorem uniform_ideal (n : ℕ) :
    integralCycleIdeal E (uniformCycle ι n) = (∏ i, E i) ^ n := by
  induction n with
  | zero =>
    rw [show uniformCycle ι 0 = 0 by funext i; simp [uniformCycle],
      integralCycleIdeal_zero, pow_zero]
  | succ n ih =>
    have he : uniformCycle ι (n+1) = uniformCycle ι n + uniformCycle ι 1 := by
      funext i
      simp [uniformCycle]
    have h1 : integralCycleIdeal E (uniformCycle ι 1) = ∏ i, E i := by
      simp [integralCycleIdeal, cycleIdeal, uniformCycle]
    rw [he, ideal_add_effective E (uniform_nonneg n) (uniform_nonneg 1), h1, ih, pow_succ']

abbrev twisted (B : ICycle ι) : X.Modules := cycleTwist (integralCycleIdeal E B) F

abbrev onCycle (B D : ICycle ι) : X.Modules :=
  cycleQuotient (integralCycleIdeal E D) (twisted E F B)

abbrev restriction (B D : ICycle ι) :
    fieldH ρ f 0 (twisted E F B) →ₗ[K] fieldH ρ f 0 (onCycle E F B D) :=
  fieldMap ρ f 0 (cokernel.π (C := X.Modules)
    (cycleTwistι (integralCycleIdeal E D) (twisted E F B)))

def dimensions : CycleDimensions ι where
  h B := hDim ρ f 1 (twisted E F B)
  q0 B D := hDim ρ f 0 (onCycle E F B D)
  q1 B D := hDim ρ f 1 (onCycle E F B D)
  im B D := Module.finrank K (LinearMap.range (restriction ρ f E F B D))

variable [F.IsCoherent]

theorem twisted_qc (B : ICycle ι) : (twisted E F B).IsQuasicoherent := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  exact Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple
    (integralCycleIdeal E B) 1 F

theorem dimensions_origin : (dimensions ρ f E F).h 0 = (hDim ρ f 1 F : ℤ) := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  change (hDim ρ f 1 (cycleTwist (integralCycleIdeal E 0) F) : ℤ) = _
  rw [integralCycleIdeal_zero]
  letI := unit_twist_iso F
  exact congrArg Int.ofNat (hDim_iso ρ f 1 (asIso (cycleTwistι 1 F)))

theorem iterated_hDim {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    hDim ρ f 1 (cycleTwist (integralCycleIdeal E D) (twisted E F B)) =
      hDim ρ f 1 (twisted E F (B + D)) := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  unfold twisted
  rw [ideal_add_effective E hB hD]
  exact hDim_iso ρ f 1 (productTwistIso _ _ F)

abbrev layer (B D : ICycle ι) (i : ι) : X.Modules :=
  letI := twisted_qc E F B
  componentLayer (E i) (integralCycleIdeal E D) (twisted E F B)

def LayersFinite : Prop := ∀ B D i, 0 ≤ B → 0 ≤ D → finite01 ρ f (layer E F B D i)

theorem onCycle_empty (B : ICycle ι) : IsZero (onCycle E F B 0) := by
  letI := twisted_qc E F B
  unfold onCycle
  rw [integralCycleIdeal_zero]
  exact unit_quotient_zero _

theorem onCycle_bump (B D : ICycle ι) (i : ι) (hD : 0 ≤ D) :
    onCycle E F B (bump D i) =
      cycleQuotient (E i * integralCycleIdeal E D) (twisted E F B) := by
  unfold onCycle bump
  rw [integralCycleIdeal_bump E D hD i]

/-- A nonzero restriction on each individual component suffices.
The witnessing global section may depend on the component. -/
theorem restriction_witness
    (a : ∀ i, ∃ x, restriction ρ f E F 0 (basisCycle i) x ≠ 0)
    (D : ICycle ι) (hD : 0 ≤ D) (hne : D ≠ 0) :
    ∃ x, restriction ρ f E F 0 D x ≠ 0 := by
  letI := twisted_qc E F 0
  refine induction_by_bumps (fun C => C ≠ 0 → ∃ x, restriction ρ f E F 0 C x ≠ 0)
    (fun h => False.elim (h rfl)) ?_ D hD hne
  intro C i hC ih _
  by_cases he : C = 0
  · subst C
    rw [bump_eq_add_basis, zero_add]
    exact a i
  obtain ⟨x,hx⟩ := ih he
  refine ⟨x, fun hz => hx ?_⟩
  -- Abstract the ideal before eliminating its equality. Rewriting inside
  -- the chosen cokernel projection directly has an ill-typed motive.
  have aux (P : X.IdealSheafData) (hP : P = E i * integralCycleIdeal E C)
      (hzP : fieldMap ρ f 0 (cokernel.π (C := X.Modules)
        (cycleTwistι P (twisted E F 0))) x = 0) :
      restriction ρ f E F 0 C x = 0 := by
    subst P
    have h := fieldMap_composite ρ f 0
      (finiteCycleStep_restriction_π (E i) (integralCycleIdeal E C) (twisted E F 0)) x
    rw [hzP, map_zero] at h
    exact h.symm
  exact aux (integralCycleIdeal E (bump C i))
    (integralCycleIdeal_bump E C hC i) hz

theorem block_finite (hf : LayersFinite ρ f E F)
    {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) : finite01 ρ f (onCycle E F B D) := by
  letI := twisted_qc E F B
  apply induction_by_bumps (fun C => finite01 ρ f (onCycle E F B C))
    (finite01_zero ρ f (onCycle_empty E F B)).1 _ D hD
  intro C i hC ih
  rw [onCycle_bump E F B C i hC]
  exact field_finite_middle ρ f
    (finiteCycleStep (E i) (integralCycleIdeal E C) (twisted E F B))
    (finiteCycleStep_shortExact _ _ _) (hf B C i hB hC) ih

section Proper

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f] (r : ExceptionalFamily f E)

include r

theorem block_dimensions (hf : LayersFinite ρ f E F)
    {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) (i : ι) :
    fieldEuler ρ f (onCycle E F B (bump D i)) =
      fieldEuler ρ f (layer E F B D i) + fieldEuler ρ f (onCycle E F B D) ∧
    hDim ρ f 0 (onCycle E F B (bump D i)) ≤
      hDim ρ f 0 (layer E F B D i) + hDim ρ f 0 (onCycle E F B D) ∧
    hDim ρ f 1 (onCycle E F B (bump D i)) ≤
      hDim ρ f 1 (layer E F B D i) + hDim ρ f 1 (onCycle E F B D) := by
  letI := twisted_qc E F B
  have h := block_finite ρ f E F hf hB (hD.trans (le_bump D i))
  rw [onCycle_bump E F B D i hD] at h ⊢
  exact field_dimensions ρ f
    (finiteCycleStep (E i) (integralCycleIdeal E D) (twisted E F B))
    (finiteCycleStep_shortExact _ _ _) (hf _ _ _ hB hD) h (block_finite ρ f E F hf hB hD)
    (finiteCycleStep_h1_surjective f (E i) (integralCycleIdeal E D) (twisted E F B)
      r.proj r.closed)

/-- Use the projection to (J^n)^1. This avoids treating the two models
of the quotient by J^n as definitionally equal. -/
theorem stable_restriction (B : ICycle ι) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Function.Bijective
      (fieldMap ρ f 1 (cokernel.π (C := X.Modules)
        (cycleTwistι (integralCycleIdeal E (uniformCycle ι n)) (twisted E F B)))) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (twisted E F B).IsCoherent := coherent_ideal_power_multiple (integralCycleIdeal E B) 1 F
  let J := ∏ i, E i
  obtain ⟨N,hN⟩ := eventual_bijective_resolution_h1 f J (twisted E F B)
    r.proj r.closed r.away r.support
  refine ⟨N, fun n hn => ?_⟩
  rw [uniform_ideal E n]
  exact ⟨injective_idealCohomologyProj_of_pow_le A f (J ^ n) J (twisted E F B) 1 1 n
    (by rw [pow_one]) (hN n hn).1,
    surjective_idealCohomologyProj_of_isZero A f (J ^ n) (twisted E F B) 1 1
      (ideal_power_h2_zero f (J ^ n) 1 (twisted E F B) r.proj r.closed)⟩

theorem stable_equiv (B : ICycle ι) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nonempty
      (fieldH ρ f 1 (twisted E F B) ≃ₗ[K] fieldH ρ f 1 (onCycle E F B (uniformCycle ι n))) := by
  obtain ⟨N,hN⟩ := stable_restriction ρ f E F r B
  exact ⟨N, fun n hn => ⟨LinearEquiv.ofBijective _ (hN n hn)⟩⟩

theorem twisted_finite (hf : LayersFinite ρ f E F) {B : ICycle ι} (hB : 0 ≤ B) :
    FiniteDimensional K (fieldH ρ f 1 (twisted E F B)) := by
  obtain ⟨n,hn⟩ := stable_equiv ρ f E F r B
  obtain ⟨e⟩ := hn n le_rfl
  letI := (block_finite ρ f E F hf hB (uniform_nonneg n)).2
  exact Module.Finite.equiv e.symm

theorem restriction_surjective (B D : ICycle ι) :
    Function.Surjective (fieldMap ρ f 1
      (idealPowerQuotientShortComplex (integralCycleIdeal E D) 1 (twisted E F B)).g) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (twisted E F B).IsCoherent := coherent_ideal_power_multiple (integralCycleIdeal E B) 1 F
  exact surjective_idealCohomologyProj_of_isZero A f (integralCycleIdeal E D)
    (twisted E F B) 1 1 (ideal_power_h2_zero f _ 1 (twisted E F B) r.proj r.closed)

/-- All finiteness, restriction and stabilization fields are proved here. -/
theorem dimensions_valid (hf : LayersFinite ρ f E F) : (dimensions ρ f E F).Valid := by
  constructor
  · intro B _
    exact (finite01_zero ρ f (onCycle_empty E F B)).2
  · intro B D hB hD
    obtain ⟨h₀,h₁⟩ := block_finite ρ f E F hf hB hD
    letI : FiniteDimensional K (fieldH ρ f 0 (onCycle E F B D)) := h₀
    letI : FiniteDimensional K (fieldH ρ f 1 (onCycle E F B D)) := h₁
    letI : FiniteDimensional K (fieldH ρ f 1 (twisted E F B)) :=
      twisted_finite ρ f E F r hf hB
    let p : fieldH ρ f 1 (twisted E F B) →ₗ[K] fieldH ρ f 1 (onCycle E F B D) :=
      fieldMap ρ f 1
        (idealPowerQuotientShortComplex (integralCycleIdeal E D) 1 (twisted E F B)).g
    have h := LinearMap.finrank_range_add_finrank_ker p
    have hs : Function.Surjective p := restriction_surjective ρ f E F r B D
    rw [range_dim_of_surjective p hs] at h
    have hq : hDim ρ f 1 (onCycle E F B D) ≤ hDim ρ f 1 (twisted E F B) :=
      (Nat.le_add_right _ _).trans h.le
    exact ⟨Int.ofNat_nonneg _, Int.ofNat_le.mpr (range_dim_le (restriction ρ f E F B D)),
      Int.ofNat_le.mpr hq⟩
  · intro B D hB hD
    letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
    have ht := twisted_finite ρ f E F r hf (add_nonneg hB hD)
    have ha : FiniteDimensional K
        (fieldH ρ f 1 (cycleTwist (integralCycleIdeal E D) (twisted E F B))) := by
      have e := fieldEquiv ρ f 1
        (productTwistIso (integralCycleIdeal E D) (integralCycleIdeal E B) F)
      letI ht' : FiniteDimensional K (fieldH ρ f 1
          (cycleTwist (integralCycleIdeal E D * integralCycleIdeal E B) F)) := by
        unfold twisted at ht
        rw [ideal_add_effective E hB hD] at ht
        exact ht
      exact Module.Finite.equiv e.symm
    have he := field_difference ρ f
      (idealPowerQuotientShortComplex (integralCycleIdeal E D) 1 (twisted E F B))
      (idealPowerQuotientShortComplex_shortExact _ _ _) ha
      (twisted_finite ρ f E F r hf hB) (block_finite ρ f E F hf hB hD)
      (restriction_surjective ρ f E F r B D)
    change (hDim ρ f 1 (cycleTwist (integralCycleIdeal E D) (twisted E F B)) : ℤ) -
      hDim ρ f 1 (twisted E F B) = _ at he
    rw [iterated_hDim ρ f E F hB hD] at he
    exact he
  · intro B _
    obtain ⟨n,hn⟩ := stable_equiv ρ f E F r B
    obtain ⟨e⟩ := hn n le_rfl
    exact ⟨uniformCycle ι n, uniform_nonneg n, congrArg Int.ofNat e.finrank_eq⟩

end Proper

end QHD.StacksBridge

#print axioms QHD.StacksBridge.restriction_witness
#print axioms QHD.StacksBridge.block_dimensions
#print axioms QHD.StacksBridge.stable_restriction
#print axioms QHD.StacksBridge.dimensions_valid
