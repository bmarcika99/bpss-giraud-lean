import QHD.StacksBridge.CanonicalResidues
import QHD.StacksBridge.GoodCharacteristicTerminal
import QHD.GoodCharacteristic.AffineSymbols
import QHD.GoodCharacteristic.Power

/-! # The finite logarithmic comparison on the intrinsic two-open cover

The normal and tangential coordinates are supplied by the existing
RationalPair.Pairs construction. The filtration is constructed on a
specified effective cycle and its layers are checked using the finite
residue certificate, rather than a characteristic-zero embedding. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {H : Type w} [Field H] [Algebra K H]
    {d : PowerData K H M} {B : ParameterAtlas d}
    {C : RationalPair ρ f E O S L B.atlas}
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

/-- The nonzero restriction comparison on one actual permitted step.
Only the coefficient of this particular step is required to be nonzero. -/
theorem RationalPair.Pairs.image_over (p : C.Pairs)
    (v : ∀ i, C.Visible i) (o : C.Exhausts)
    (det : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (triv : ProjectiveLineRestrictions ρ f E M O 0)
    (t : ComponentSequences E O S L) {W : ICycle ι} {i : ι}
    (hW : 0 ≤ W) (hp : M.Permitted (logClass M.canonicalCycle) W i)
    (hn : M.residueOver K d.extra i (W i) ≠ 0) :
    (dimensions ρ f E S).im W (basisCycle i) ≤
      (dimensions ρ f E O).im W (basisCycle i) := by
  letI hO := (components_finite_of_p1 ρ f E triv W i hW).1
  letI hS := (components_finite_of_normal ρ f E (components_finite_of_p1 ρ f E triv)
    (components_finite_of_p1 ρ f E det) t W i hW).1
  obtain ⟨j⟩ := p.normal hW i
  have hj := p.bijective hW j det M.canonicalCycle_spec hp
  obtain ⟨D⟩ := j.reduction hW v o
  obtain ⟨g,r,comm,act⟩ := D.square_of_residueOver (B := B) hj
  exact Int.ofNat_le.mpr (residue_image_bound (restriction ρ f E S W (basisCycle i))
    (restriction ρ f E O W (basisCycle i)) j.map hj.2 g r _ hn comm act)

/-- All terminal shifts which occur in the bounded thickening are good.
The rational residue is used only to establish a nonzero integer factor. -/
theorem terminal_scalar_ne_zero {W T : ICycle ι} (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hbad : (M.residueBadInteger d.extra W T : K) ≠ 0)
    (hpos : ∀ i, logClass M.canonicalCycle i < (W i : ℚ)) :
    ∀ (i : ι) (n : ℕ), n < (T i).toNat →
      M.residueOver K d.extra i (W i + n) ≠ 0 := by
  intro i n hn
  have hWi : 0 ≤ W i := hW i
  have hTi : 0 ≤ T i := hT i
  let k : ℕ := (W i).toNat + n
  have hk : (k : ℤ) = W i + (n : ℤ) := by
    dsimp [k]
    rw [Int.toNat_of_nonneg hWi]
  have hkr : k < (W i + T i).toNat := by omega
  have hq : (k : ℚ) ≠ logClass M.canonicalCycle i := by
    have hh : (k : ℚ) = (W i : ℚ) + (n : ℚ) := by exact_mod_cast hk
    rw [hh]
    have hn' : 0 ≤ (n : ℚ) := Nat.cast_nonneg _
    linarith [hpos i]
  rw [← hk]
  exact M.residueOver_ne_zero_of_residueBadInteger d.extra W T hbad i k hkr hq

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

/-- Construct the bounded Cech filtration on the graph-dependent cycle.
This replaces the `HasBoundedNormalCharts` input of stage 1 by the
existing geometric pair, with no arbitrary-cohomology comparison input. -/
theorem RationalPair.Pairs.boundedCharts (p : C.Pairs) (r : ExceptionalFamily f E)
    {W T : ICycle ι} (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hbad : (M.residueBadInteger d.extra W T : K) ≠ 0)
    (hpos : ∀ i, logClass M.canonicalCycle i < (W i : ℚ)) :
    HasBoundedNormalCharts
      (fun i n => M.residueOver K d.extra i (W i + n)) (fun i n => n < (T i).toNat)
      (fieldH ρ f 1 (onCycle E L W T)) (fieldH ρ f 1 (onCycle E S W T))
      (fieldH ρ f 1 (onCycle E O W T)) := by
  let a := p.layers hW
  let Q := C.double hW a
  obtain ⟨u⟩ := Q.U.connection_exists
  obtain ⟨v⟩ := Q.V.connection_exists
  obtain ⟨l,el,sl⟩ := (C.lineModel hW a).ambient.on_cycle r hT
  obtain ⟨s,es,ss⟩ := (C.fieldModel hW a).ambient.on_cycle r hT
  obtain ⟨o,eo,so⟩ := (C.functionModel hW a).ambient.on_cycle r hT
  let c : ι → ℕ → K := fun i n => M.residueOver K d.extra i (W i + n)
  have hc : ∀ i n, n < (T i).toNat → c i n ≠ 0 :=
    terminal_scalar_ne_zero (d := d) hW hT hbad hpos
  have he (D : ICycle ι) (i : ι) (hD : 0 ≤ D)
      (_ : (D i).toNat < (T i).toNat) : B.atlas.weightScalar (W+D) i = c i (D i).toNat := by
    rw [B.weightScalar_eq_residueOver]
    change M.residueOver K d.extra i (W i + D i) =
      M.residueOver K d.extra i (W i + ((D i).toNat : ℤ))
    rw [Int.toNat_of_nonneg (hD i)]
  exact ⟨⟨u.row.row hT,v.row.row hT,Q.dl.reduce hT,Q.ds.reduce hT,Q.do'.reduce hT,
      Q.square₀ u v hT,Q.square₁ u v hT,l,s,o,el,es,eo,sl,ss,so⟩,
    u.filtered_bounded hT c hc he Q.charts,v.filtered_bounded hT c hc he Q.overlap⟩

/-- Terminal comparison with its bounded filtration constructed from the
rational pair, not assumed as part of the geometric input. -/
theorem RationalPair.Pairs.terminal_bound_over (p : C.Pairs) (r : ExceptionalFamily f E)
    (a : ProjectiveLineRestrictions ρ f E M O 0)
    (c : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) (hr : M.RationalNumerical)
    {W T : ICycle ι} (hW : 0 ≤ W) (hT : 0 ≤ T)
    (hdeg : ∀ i, M.irow W i ≤ logDegree M i)
    (hcor : ∀ i, M.irow T i ≤ -max 0 (M.irow W i))
    (hbad : (M.residueBadInteger d.extra W T : K) ≠ 0)
    (hpos : ∀ i, logClass M.canonicalCycle i < (W i : ℚ)) :
    (dimensions ρ f E S).h W ≤ (dimensions ρ f E L).h W + (dimensions ρ f E O).h W := by
  exact good_characteristic_terminal_bound r a c t hr hW hT hdeg hcor d.extra hbad hpos
    (p.boundedCharts r hW hT hbad hpos)

end QHD.StacksBridge.OpenCech
