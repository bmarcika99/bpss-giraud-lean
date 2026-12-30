import QHD.GoodCharacteristic.Power
import Mathlib.Data.Nat.Factorial.Basic

/-! # The graph-only good-characteristic hypothesis

The numerical certificate chooses a least feasible logarithmic cycle, a
terminal correction and one chain between two nodes. Its bad integer also
contains a factorial: the chart and common-generator constructions require
only a bounded supply of distinct scalars. The bound depends on the number
of vertices, not on the surface or the coefficient field.

`GoodCharacteristic` is the nonvanishing of this one integer in the field.
It does not contain any geometric conclusion or infinite-field assumption.
-/

noncomputable section

namespace QHD.Numerical.Intersection

open QHD.Numerical QHD.Geometry QHD.Geometry.CoreMatching

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A bound for the finite sets avoided in the chart construction. -/
def chartCardinalityBound (_M : Intersection ι) : ℕ :=
  (Fintype.card ι) ^ 2 + 1

theorem card_le_chartCardinalityBound (M : Intersection ι) :
    Fintype.card ι ≤ M.chartCardinalityBound := by
  unfold chartCardinalityBound
  by_cases hn : Fintype.card ι = 0
  · simp [hn]
  · have hp : 1 ≤ Fintype.card ι := Nat.one_le_iff_ne_zero.mpr hn
    have hm : Fintype.card ι ≤ Fintype.card ι * Fintype.card ι := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Fintype.card ι) hp
    simpa only [pow_two] using hm.trans (Nat.le_succ _)

/-- All choices in this record are made from the intersection matrix. -/
structure GraphCertificate (M : Intersection ι) where
  W : ICycle ι
  T : ICycle ι
  x : ι
  i : ι
  y : ι
  p : ℤ
  q : ℤ
  least : M.LeastFeasible (logClass M.canonicalCycle) W
  effective : 0 ≤ T
  correction : ∀ j, M.irow T j ≤ -max 0 (M.irow W j)
  chain : CoreChain M x i y p q
  left_node : 3 ≤ M.valency x
  right_node : 3 ≤ M.valency y
  positive : 0 < q

namespace GraphCertificate

variable {M : Intersection ι} (C : GraphCertificate M)

/-- The factorial supplies the finite number of scalars needed by the
geometric constructors. The other factor is the residue and determinant
certificate from the bounded Giraud comparison. -/
def badInteger : ℤ :=
  ((M.chartCardinalityBound + 1).factorial : ℤ) *
    M.geometricBadInteger 0 C.W C.T C.q

theorem badInteger_ne_zero : C.badInteger ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast Nat.factorial_ne_zero (M.chartCardinalityBound + 1)
  · exact M.geometricBadInteger_ne_zero 0 C.W C.T (ne_of_gt C.positive)

theorem badInteger_factors {K : Type*} [Field K]
    (h : (C.badInteger : K) ≠ 0) :
    ((M.chartCardinalityBound + 1).factorial : K) ≠ 0 ∧
      (M.geometricBadInteger 0 C.W C.T C.q : K) ≠ 0 := by
  unfold badInteger at h
  simp only [Int.cast_mul, Int.cast_natCast] at h
  exact ⟨fun hz => h (by rw [hz, zero_mul]),
    fun hz => h (by rw [hz, mul_zero])⟩

end GraphCertificate

variable (M : Intersection ι)

theorem exists_graphCertificate (hc : M.CutConnected)
    (hd : ∀ i, M.entry i i ≤ -2) (hn : TwoNodes M) :
    Nonempty (GraphCertificate M) := by
  obtain ⟨W,T,x,i,y,p,q,hW,hT,hcor,chain,hx,hy,hq,_⟩ :=
    M.exists_good_characteristic_certificate hc hd hn 0
  exact ⟨{
    W := W
    T := T
    x := x
    i := i
    y := y
    p := p
    q := q
    least := hW
    effective := hT
    correction := hcor
    chain := chain
    left_node := hx
    right_node := hy
    positive := hq }⟩

/-- A single nonzero integer attached to the graph. The fallback value is
used only when no two-node numerical certificate exists. -/
def badCharacteristicInteger : ℤ := by
  classical
  exact if h : Nonempty (GraphCertificate M) then
    (Classical.choice h).badInteger else 1

theorem badCharacteristicInteger_ne_zero : M.badCharacteristicInteger ≠ 0 := by
  classical
  by_cases h : Nonempty (GraphCertificate M)
  · simp only [badCharacteristicInteger, dif_pos h]
    exact (Classical.choice h).badInteger_ne_zero
  · simp only [badCharacteristicInteger, dif_neg h]
    exact one_ne_zero

/-- The sole characteristic restriction at the intrinsic theorem boundary. -/
def GoodCharacteristic (K : Type*) [Field K] : Prop :=
  (M.badCharacteristicInteger : K) ≠ 0

/-- Characteristic zero is automatically good for every graph. -/
theorem goodCharacteristic_of_charZero (K : Type*) [Field K] [CharZero K] :
    M.GoodCharacteristic K := by
  unfold GoodCharacteristic
  exact_mod_cast M.badCharacteristicInteger_ne_zero

/-- Recover the chosen certificate from the graph-only hypothesis. -/
theorem certificate_of_goodCharacteristic {K : Type*} [Field K]
    (hc : M.CutConnected) (hd : ∀ i, M.entry i i ≤ -2) (hn : TwoNodes M)
    (hgood : M.GoodCharacteristic K) :
    ∃ C : GraphCertificate M,
      ((M.chartCardinalityBound + 1).factorial : K) ≠ 0 ∧
      (M.geometricBadInteger 0 C.W C.T C.q : K) ≠ 0 := by
  classical
  have hC := M.exists_graphCertificate hc hd hn
  have hbad : ((Classical.choice hC).badInteger : K) ≠ 0 := by
    simpa only [GoodCharacteristic, badCharacteristicInteger, dif_pos hC] using hgood
  exact ⟨Classical.choice hC, (Classical.choice hC).badInteger_factors hbad⟩

end QHD.Numerical.Intersection
