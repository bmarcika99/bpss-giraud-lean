import QHD.StacksBridge.ComponentCohomology
import QHD.GoodCharacteristic.Arithmetic
import QHD.GoodCharacteristic.NormalFiltration

/-! # Graph-dependent terminal restriction in arbitrary characteristic

The normal/tangent component sequence reduces the vector-bundle peeling
argument to the two line-bundle degree estimates. No effective Serre
vanishing or uniform bound on the singularity's stabilization index is
assumed: the existing stabilization theorem is used only to deduce global
vanishing from vanishing on every effective cycle.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.Geometry.CycleDimensions

open QHD.Numerical

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {P : CycleDimensions ι}

/-- The first cohomology is computed on a specified cycle as soon as the
further twist has zero first cohomology. -/
theorem h_eq_q1_of_vanishing (v : P.Valid) {B D : ICycle ι}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hz : P.h (B + D) = 0) :
    P.h B = (P.q1 B D : ℤ) := by
  have h := v.difference B D hB hD
  obtain ⟨_,hi,hq⟩ := v.bounds B D hB hD
  unfold chi at h
  omega

end QHD.Geometry.CycleDimensions

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {A K : Type u} [CommRing A] [Field K] {X : Scheme.{u}}
variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
variable {M : Intersection ι} {O S L : X.Modules}
variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

/-- Rank-two version of nef cycle vanishing for the normal/tangent
extension. All hypotheses are ordinary component geometry, not a
vanishing assumption for S. -/
theorem normal_nef_h1_zero (r : ExceptionalFamily f E)
    (a : ProjectiveLineRestrictions ρ f E M O 0)
    (c : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) (hr : M.RationalNumerical)
    {B : ICycle ι} (hB : 0 ≤ B)
    (hO : ∀ i, M.irow B i ≤ 0) (hL : ∀ i, M.irow B i ≤ logDegree M i) :
    (dimensions ρ f E S).h B = 0 := by
  have a₀ := components_finite_of_p1 ρ f E a
  have c₀ := components_finite_of_p1 ρ f E c
  have s₀ := components_finite_of_normal ρ f E a₀ c₀ t
  have hf := layers_finite_of_components ρ f E S s₀
  have v := dimensions_valid ρ f E S r hf
  obtain ⟨D,hD,he⟩ := v.stable B hB
  suffices hh : (dimensions ρ f E S).q1 B D = 0 by
    rw [he, hh, Int.ofNat_zero]
  apply M.nef_cycle_induction hr
    (fun C => (dimensions ρ f E S).q1 B C = 0) (v.zero B hB).2 _ D hD
  intro C i hC hi hrow ih
  let C₀ := C - basisCycle i
  have hC₀ : 0 ≤ C₀ := sub_basis_nonneg hC hi
  have hBC : 0 ≤ B + C₀ := add_nonneg hB hC₀
  have hadd : M.irow (B+C₀) i = M.irow B i + M.irow C₀ i := by
    simp [Intersection.irow, mul_add, Finset.sum_add_distrib]
  have hrow' : M.irow C₀ i ≤ 1 := hrow
  have h₁ := (dimensions_of_p1 ρ f E a hBC i).2
  have h₂ := (dimensions_of_p1 ρ f E c hBC i).2
  have hzO : hDim ρ f 1 (onComponent E O (B+C₀) i) = 0 := by
    change (hDim ρ f 1 (onComponent E O (B+C₀) i) : ℤ) =
      max 0 (-(0 - M.irow (B+C₀) i) - 1) at h₁
    rw [hadd, max_eq_left (show -(0 - (M.irow B i + M.irow C₀ i)) - 1 ≤ 0 by
      linarith [hO i])] at h₁
    omega
  have hzL : hDim ρ f 1 (onComponent E L (B+C₀) i) = 0 := by
    rw [hadd, max_eq_left (show -(logDegree M i - (M.irow B i + M.irow C₀ i)) - 1 ≤ 0 by
      linarith [hL i])] at h₂
    omega
  letI : FiniteDimensional K (fieldH ρ f 1 (onComponent E O (B+C₀) i)) :=
    (a₀ (B+C₀) i hBC).2
  letI : FiniteDimensional K (fieldH ρ f 1 (onComponent E L (B+C₀) i)) :=
    (c₀ (B+C₀) i hBC).2
  letI : FiniteDimensional K (fieldH ρ f 1 (onComponent E S (B+C₀) i)) :=
    (s₀ (B+C₀) i hBC).2
  let seq := t (B+C₀) i hBC
  have hle := exact_dim_le (field_exact ρ f (ShortComplex.mk seq.normal seq.tangent seq.zero)
    seq.exactness 1)
  change hDim ρ f 1 (onComponent E S (B+C₀) i) ≤
    hDim ρ f 1 (onComponent E O (B+C₀) i) +
      hDim ρ f 1 (onComponent E L (B+C₀) i) at hle
  have hzS : hDim ρ f 1 (onComponent E S (B+C₀) i) = 0 := by omega
  have hb := (block_dimensions ρ f E S r hf hB hC₀ i).2.2
  have hbump : bump C₀ i = C := bump_sub_basis C i
  rw [hbump, hDim_iso ρ f 1 (layerIsoComponent E S hB hC₀ i), hzS, zero_add] at hb
  change hDim ρ f 1 (onCycle E S B C₀) = 0 at ih
  rw [ih] at hb
  exact Nat.eq_zero_of_le_zero hb

/-- A graph-dependent finite cycle computes all three terminal H¹ groups.
The cycle T may be any effective correction satisfying the displayed
row inequalities (and such a cycle exists by exists_terminal_correction). -/
theorem terminal_restriction_dimensions (r : ExceptionalFamily f E)
    (a : ProjectiveLineRestrictions ρ f E M O 0)
    (c : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) (hr : M.RationalNumerical)
    {W T : ICycle ι} (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hdeg : ∀ i, M.irow W i ≤ logDegree M i)
    (hcor : ∀ i, M.irow T i ≤ -max 0 (M.irow W i)) :
    (dimensions ρ f E O).h W = ((dimensions ρ f E O).q1 W T : ℤ) ∧
    (dimensions ρ f E L).h W = ((dimensions ρ f E L).q1 W T : ℤ) ∧
    (dimensions ρ f E S).h W = ((dimensions ρ f E S).q1 W T : ℤ) := by
  have a₀ := components_finite_of_p1 ρ f E a
  have c₀ := components_finite_of_p1 ρ f E c
  have s₀ := components_finite_of_normal ρ f E a₀ c₀ t
  have vo := dimensions_valid ρ f E O r (layers_finite_of_components ρ f E O a₀)
  have vl := dimensions_valid ρ f E L r (layers_finite_of_components ρ f E L c₀)
  have vs := dimensions_valid ρ f E S r (layers_finite_of_components ρ f E S s₀)
  obtain ⟨ho,hl⟩ := M.terminal_correction_degrees hdeg hcor
  have hWT := add_nonneg hW hT
  have hzo := CycleDimensions.vanishing_of_nef vo (dimensions_line ρ f E r a) hr hWT ho
  have hzl := CycleDimensions.vanishing_of_nef vl (dimensions_line ρ f E r c) hr hWT hl
  have hzs := normal_nef_h1_zero r a c t hr hWT ho hl
  exact ⟨CycleDimensions.h_eq_q1_of_vanishing vo hW hT hzo,
    CycleDimensions.h_eq_q1_of_vanishing vl hW hT hzl,
    CycleDimensions.h_eq_q1_of_vanishing vs hW hT hzs⟩

/-- The resulting terminal inequality once the bounded geometric logarithmic
filtration has been constructed. This theorem deliberately does not assert
that construction in positive characteristic. -/
theorem good_characteristic_terminal_bound (r : ExceptionalFamily f E)
    (a : ProjectiveLineRestrictions ρ f E M O 0)
    (c : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) (hr : M.RationalNumerical)
    {W T : ICycle ι} (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hdeg : ∀ i, M.irow W i ≤ logDegree M i)
    (hcor : ∀ i, M.irow T i ≤ -max 0 (M.irow W i))
    (extra : ℕ) (hbad : (M.residueBadInteger extra W T : K) ≠ 0)
    (hpos : ∀ i, Intersection.logClass M.canonicalCycle i < (W i : ℚ))
    (hcharts : HasBoundedNormalCharts
      (fun i n => M.residueOver K extra i (W i + n)) (fun i n => n < (T i).toNat)
      (fieldH ρ f 1 (onCycle E L W T)) (fieldH ρ f 1 (onCycle E S W T))
      (fieldH ρ f 1 (onCycle E O W T))) :
    (dimensions ρ f E S).h W ≤ (dimensions ρ f E L).h W + (dimensions ρ f E O).h W := by
  have a₀ := components_finite_of_p1 ρ f E a
  have c₀ := components_finite_of_p1 ρ f E c
  have s₀ := components_finite_of_normal ρ f E a₀ c₀ t
  letI : FiniteDimensional K (fieldH ρ f 1 (onCycle E O W T)) :=
    (block_finite ρ f E O (layers_finite_of_components ρ f E O a₀) hW hT).2
  letI : FiniteDimensional K (fieldH ρ f 1 (onCycle E L W T)) :=
    (block_finite ρ f E L (layers_finite_of_components ρ f E L c₀) hW hT).2
  letI : FiniteDimensional K (fieldH ρ f 1 (onCycle E S W T)) :=
    (block_finite ρ f E S (layers_finite_of_components ρ f E S s₀) hW hT).2
  have hn : ∀ (i : ι) (n : ℕ), n < (T i).toNat →
      M.residueOver K extra i (W i + n) ≠ 0 := by
    intro i n hn
    have hWi : 0 ≤ W i := hW i
    have hTi : 0 ≤ T i := hT i
    let k : ℕ := (W i).toNat + n
    have hk : (k : ℤ) = W i + (n : ℤ) := by
      dsimp [k]
      rw [Int.toNat_of_nonneg hWi]
    have hkr : k < (W i + T i).toNat := by omega
    have hq : (k : ℚ) ≠ Intersection.logClass M.canonicalCycle i := by
      have hh : (k : ℚ) = (W i : ℚ) + (n : ℚ) := by exact_mod_cast hk
      rw [hh]
      have hn' : 0 ≤ (n : ℚ) := Nat.cast_nonneg _
      linarith [hpos i]
    rw [← hk]
    exact M.residueOver_ne_zero_of_residueBadInteger extra W T hbad i k hkr hq
  obtain ⟨ho,hl,hs⟩ := terminal_restriction_dimensions r a c t hr hW hT hdeg hcor
  have h := terminal_dimension_of_bounded_normal_charts hn hcharts
  rw [hs,hl,ho]
  change (Module.finrank K (fieldH ρ f 1 (onCycle E S W T)) : ℤ) ≤
    (Module.finrank K (fieldH ρ f 1 (onCycle E L W T)) : ℤ) +
      (Module.finrank K (fieldH ρ f 1 (onCycle E O W T)) : ℤ)
  exact_mod_cast h

end QHD.StacksBridge
