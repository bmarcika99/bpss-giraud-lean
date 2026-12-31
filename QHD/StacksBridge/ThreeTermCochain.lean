import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.ShortComplex.Basic

/-! # Placing a short complex in cohomological degrees zero through two -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

universe u v

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  (S : ShortComplex C)

abbrev threeTermX (i : ℤ) : C :=
  if i = 0 then S.X₁ else if i = 1 then S.X₂ else if i = 2 then S.X₃ else 0

def threeTermD (i j : ℤ) : threeTermX S i ⟶ threeTermX S j :=
  if hi : i = 0 then
    if hj : j = 1 then by subst i; subst j; exact S.f else 0
  else if hi' : i = 1 then
    if hj' : j = 2 then by subst i; subst j; exact S.g else 0
  else 0

theorem threeTermD_shape (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel i j) :
    threeTermD S i j = 0 := by
  change ¬ i + 1 = j at h
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 1 := by omega
    simp [threeTermD, hj]
  by_cases hi' : i = 1
  · subst i
    have hj' : j ≠ 2 := by omega
    simp [threeTermD, hj']
  simp [threeTermD, hi, hi']

theorem threeTermD_sq (i : ℤ) :
    threeTermD S i (i+1) ≫ threeTermD S (i+1) (i+1+1) = 0 := by
  by_cases hi : i = 0
  · subst i
    exact S.zero
  by_cases hi' : i = 1
  · subst i
    change S.g ≫ (0 : S.X₃ ⟶ threeTermX S 3) = 0
    exact comp_zero
  have h : threeTermD S i (i+1) = 0 := by simp [threeTermD, hi, hi']
  rw [h, zero_comp]

abbrev threeTermCochain : CochainComplex C ℤ where
  X := threeTermX S
  d := threeTermD S
  shape := threeTermD_shape S
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    subst k
    subst j
    exact threeTermD_sq S i

theorem threeTerm_vanish {i : ℤ} (h : i < 0 ∨ 2 < i) :
    IsZero ((threeTermCochain S).X i) := by
  change IsZero (threeTermX S i)
  rw [threeTermX, if_neg (show i ≠ 0 by omega), if_neg (show i ≠ 1 by omega),
    if_neg (show i ≠ 2 by omega)]
  exact isZero_zero _

theorem threeTerm_ge : (threeTermCochain S).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  exact fun _ h => threeTerm_vanish S (.inl h)

end QHD.StacksBridge.HodgeComparison
