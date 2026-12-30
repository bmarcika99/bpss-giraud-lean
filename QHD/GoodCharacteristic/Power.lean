import QHD.GoodCharacteristic.Certificate
import QHD.Log.ParameterAtlas

/-! # The coefficient-field logarithmic residue

The connection is formed by dividing by an invertible integer power,
not by choosing an algebra structure from Q. The present ordered-minor
construction of the rational volume also divides by two; this extra
factor is recorded explicitly in the numerical certificate.
-/

noncomputable section

namespace QHD.Numerical.Intersection

open QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Intersection ι)

def geometricBadInteger (extra : ℕ) (W T : ICycle ι) (q : ℤ) : ℤ :=
  2 * M.goodCharacteristicInteger extra W T q

theorem geometricBadInteger_ne_zero (extra : ℕ) (W T : ICycle ι) {q : ℤ}
    (hq : q ≠ 0) : M.geometricBadInteger extra W T q ≠ 0 :=
  mul_ne_zero (by decide) (M.goodCharacteristicInteger_ne_zero extra W T hq)

theorem geometricBadInteger_factors {K : Type*} [Field K]
    (extra : ℕ) (W T : ICycle ι) (q : ℤ)
    (h : (M.geometricBadInteger extra W T q : K) ≠ 0) :
    (2 : K) ≠ 0 ∧ (M.goodCharacteristicInteger extra W T q : K) ≠ 0 := by
  unfold geometricBadInteger at h
  rw [Int.cast_mul] at h
  have htwo : ((2 : ℤ) : K) = (2 : K) := by norm_num
  rw [htwo] at h
  exact ⟨fun hz => h (by rw [hz, zero_mul]), fun hz => h (by rw [hz, mul_zero])⟩

theorem logPower_ne_zero_of_geometricBadInteger {K : Type*} [Field K]
    (extra : ℕ) (W T : ICycle ι) (q : ℤ)
    (h : (M.geometricBadInteger extra W T q : K) ≠ 0) :
    (M.logPower extra : K) ≠ 0 := by
  have h₀ := (M.geometricBadInteger_factors extra W T q h).2
  have h₁ := (M.goodCharacteristicInteger_factors extra W T q h₀).2.2
  exact M.logPower_ne_zero_of_residueBadInteger extra W T h₁

end QHD.Numerical.Intersection

namespace QHD.Log

open QHD.Numerical QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K H : Type*} [Field K] [Field H] [Algebra K H]
    {d : PowerData K H M} (B : ParameterAtlas d)

/-- The nonzero power stored in the function field is also nonzero in K. -/
theorem PowerData.base_hn (d : PowerData K H M) : (M.logPower d.extra : K) ≠ 0 := by
  intro h
  apply d.hn
  rw [← map_natCast (algebraMap K H), h, map_zero]

/-- Identify the actual normal coefficient of the constructed atlas with
stage 1's cleared-residue arithmetic. No `Algebra ℚ K` is used. -/
theorem ParameterAtlas.weightScalar_eq_residueOver (D : ICycle ι) (i : ι) :
    B.atlas.weightScalar D i = M.residueOver K d.extra i (D i) := by
  change (M.logOrder d.extra i : K) / (M.logPower d.extra : K) + (D i : K) = _
  unfold Intersection.residueOver Intersection.clearedResidue
  push_cast
  have hp := d.base_hn
  field_simp [hp]
  <;> ring

theorem ParameterAtlas.weight_eq_residueOver (D : ICycle ι) (i : ι) :
    (B.atlas.branch i).toFrame.weight (D i) =
      algebraMap K H (M.residueOver K d.extra i (D i)) := by
  rw [B.atlas.weight_eq_map_weightScalar D i, B.weightScalar_eq_residueOver D i]

/-- The rational zero-residue cases remain zero in every characteristic. -/
theorem residueOver_eq_zero_of_rational_zero (extra : ℕ) (i : ι) (k : ℤ)
    (h : (k : ℚ) = logClass M.canonicalCycle i) : M.residueOver K extra i k = 0 := by
  have hz : (M.clearedResidue extra i k : ℚ) = 0 := by
    rw [M.clearedResidue_cast, h, sub_self, mul_zero]
  have hz' : M.clearedResidue extra i k = 0 := by exact_mod_cast hz
  simp [Intersection.residueOver, hz']

/-- The normal restriction square with the cleared residue as scalar.
This is the same geometric reduction as in the original proof. -/
theorem Reduction.square_of_residueOver
    {U W V Y : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    {D : ICycle ι} {i : ι} {S : Sections B.atlas D U W}
    {r : U →ₗ[K] V} {s : W →ₗ[K] Y} {j : Y →ₗ[K] V}
    (H₀ : Reduction S i r s j) (hj : Function.Bijective j) :
    ∃ (g : U →ₗ[K] W) (v : V →ₗ[K] Y),
      (∀ x, v (r x) = s (g x)) ∧
      ∀ y, v (j y) = M.residueOver K d.extra i (D i) • y := by
  obtain ⟨g,v,comm,scalar⟩ := H₀.square_over hj
  refine ⟨g,v,comm,?_⟩
  intro y
  rw [← B.weightScalar_eq_residueOver D i]
  exact scalar y

end QHD.Log
