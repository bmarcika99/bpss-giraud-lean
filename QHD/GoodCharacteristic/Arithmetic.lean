import QHD.Numerical.LogPower
import QHD.Geometry.LogComparison

/-! # Finite arithmetic for the good-characteristic Giraud argument

The Giraud cycles and all inequalities live over the integers and rationals,
independently of the characteristic of the coefficient field. The power
`M.logPower extra` clears the rational Chern class denominators. Only the
finitely many numerators which occur before the terminal cycle is exhausted
need to be inverted in the coefficient field.
-/

noncomputable section

namespace QHD.Numerical.Intersection

open QHD.Numerical QHD.Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Intersection ι)

/-- An effective correction of the terminal twist, with no geometric input.
The row bound makes both O(-W-T) and L(-W-T) relatively nef whenever W
is the logarithmic Giraud cycle. -/
theorem exists_terminal_correction (W : ICycle ι) :
    ∃ T : ICycle ι, 0 ≤ T ∧ ∀ i, M.irow T i ≤ -max 0 (M.irow W i) := by
  obtain ⟨b,hb⟩ := M.row_surjective
    (fun i => ((-max 0 (M.irow W i) : ℤ) : ℚ))
  have hb' (i : ι) : M.row b i = ((-max 0 (M.irow W i) : ℤ) : ℚ) :=
    congrFun hb i
  have hbn : ∀ i, 0 ≤ b i := M.cone_nonneg b (by
    intro i
    rw [hb' i]
    exact_mod_cast (neg_nonpos.mpr (le_max_left 0 (M.irow W i))))
  obtain ⟨T,hT,_⟩ := M.giraud_exists b
  refine ⟨T, ?_, ?_⟩
  · intro i
    have hi := (hbn i).trans (M.feasible_ge hT.1 i)
    exact_mod_cast hi
  · intro i
    have hi := hT.1 i
    rw [M.row_sub, M.row_cast, hb' i] at hi
    have he := sub_nonpos.mp hi
    exact_mod_cast he

/-- The two multidegree inequalities for the corrected terminal twist. -/
theorem terminal_correction_degrees {W T : ICycle ι}
    (hW : ∀ i, M.irow W i ≤ logDegree M i)
    (hT : ∀ i, M.irow T i ≤ -max 0 (M.irow W i)) :
    (∀ i, M.irow (W + T) i ≤ 0) ∧
      (∀ i, M.irow (W + T) i ≤ logDegree M i) := by
  have ha (i : ι) : M.irow (W + T) i = M.irow W i + M.irow T i := by
    simp [irow, mul_add, Finset.sum_add_distrib]
  constructor
  · intro i
    have h := le_max_right (0 : ℤ) (M.irow W i)
    rw [ha i]
    linarith [hT i]
  · intro i
    have h := le_max_left (0 : ℤ) (M.irow W i)
    rw [ha i]
    linarith [hW i, hT i]

/-- The numerator of a connection residue, with the common power as
its denominator. The integer k is the current multiplicity of E_i. -/
def clearedResidue (extra : ℕ) (i : ι) (k : ℤ) : ℤ :=
  (M.logPower extra : ℤ) * k + M.logOrder extra i

theorem clearedResidue_cast (extra : ℕ) (i : ι) (k : ℤ) :
    (M.clearedResidue extra i k : ℚ) =
      (M.logPower extra : ℚ) * ((k : ℚ) - logClass M.canonicalCycle i) := by
  unfold clearedResidue
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, M.logOrder_eq]
  ring

theorem clearedResidue_ne_zero (extra : ℕ) (i : ι) (k : ℤ)
    (h : (k : ℚ) ≠ logClass M.canonicalCycle i) :
    M.clearedResidue extra i k ≠ 0 := by
  intro he
  have hh := M.clearedResidue_cast extra i k
  rw [he, Int.cast_zero] at hh
  have hp : (M.logPower extra : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (M.logPower_pos extra))
  exact h (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hp))

/-- Reduction of the cleared residue to an arbitrary field. This is NOT a
ring homomorphism from Q: the common denominator must be invertible. -/
def residueOver (K : Type*) [Field K] (extra : ℕ) (i : ι) (k : ℤ) : K :=
  (M.clearedResidue extra i k : K) / (M.logPower extra : K)

theorem residueOver_add (K : Type*) [Field K] (extra : ℕ) (i : ι) (k j : ℤ)
    (hp : (M.logPower extra : K) ≠ 0) :
    M.residueOver K extra i (k+j) = M.residueOver K extra i k + (j : K) := by
  unfold residueOver clearedResidue
  push_cast
  field_simp [hp]
  <;> ring

/-- Include every nonzero numerator in the finite coefficient range.
The skipped zero factors are precisely the rational zero-residue cases. -/
def residueFactor (extra : ℕ) (i : ι) (k : ℕ) : ℤ :=
  if M.clearedResidue extra i k = 0 then 1 else M.clearedResidue extra i k

def residueBadInteger (extra : ℕ) (W T : ICycle ι) : ℤ :=
  (M.logPower extra : ℤ) *
    ∏ i : ι, ∏ k ∈ Finset.range ((W i + T i).toNat), M.residueFactor extra i k

theorem residueBadInteger_ne_zero (extra : ℕ) (W T : ICycle ι) :
    M.residueBadInteger extra W T ≠ 0 := by
  unfold residueBadInteger
  apply mul_ne_zero
  · exact_mod_cast (Nat.ne_of_gt (M.logPower_pos extra))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro k _
    unfold residueFactor
    split <;> simp_all

private theorem cast_ne_zero_of_dvd {K : Type*} [Field K] {a b : ℤ}
    (h : a ∣ b) (hb : (b : K) ≠ 0) : (a : K) ≠ 0 := by
  obtain ⟨c,hc⟩ := h
  intro he
  apply hb
  rw [hc, Int.cast_mul, he, zero_mul]

theorem logPower_ne_zero_of_residueBadInteger {K : Type*} [Field K]
    (extra : ℕ) (W T : ICycle ι) (h : (M.residueBadInteger extra W T : K) ≠ 0) :
    (M.logPower extra : K) ≠ 0 := by
  have hd : (M.logPower extra : ℤ) ∣ M.residueBadInteger extra W T := by
    unfold residueBadInteger
    exact dvd_mul_right _ _
  simpa only [Int.cast_natCast] using cast_ne_zero_of_dvd hd h

theorem residueOver_ne_zero_of_residueBadInteger {K : Type*} [Field K]
    (extra : ℕ) (W T : ICycle ι) (h : (M.residueBadInteger extra W T : K) ≠ 0)
    (i : ι) (k : ℕ) (hk : k < (W i + T i).toNat)
    (hn : (k : ℚ) ≠ logClass M.canonicalCycle i) :
    M.residueOver K extra i k ≠ 0 := by
  have hn' := M.clearedResidue_ne_zero extra i (k : ℤ) (by simpa only [Int.cast_natCast] using hn)
  have he : M.residueFactor extra i k = M.clearedResidue extra i k :=
    by simp [residueFactor, hn']
  have h₁ : M.residueFactor extra i k ∣
      ∏ j ∈ Finset.range ((W i + T i).toNat), M.residueFactor extra i j :=
    Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hk)
  have h₂ : (∏ j ∈ Finset.range ((W i + T i).toNat), M.residueFactor extra i j) ∣
      ∏ a : ι, ∏ j ∈ Finset.range ((W a + T a).toNat), M.residueFactor extra a j :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have h₃ : (∏ a : ι, ∏ j ∈ Finset.range ((W a + T a).toNat), M.residueFactor extra a j) ∣
      M.residueBadInteger extra W T := by
    unfold residueBadInteger
    exact dvd_mul_left _ _
  have hc := cast_ne_zero_of_dvd (h₁.trans (h₂.trans h₃)) h
  rw [he] at hc
  exact div_ne_zero hc (M.logPower_ne_zero_of_residueBadInteger extra W T h)

end QHD.Numerical.Intersection
