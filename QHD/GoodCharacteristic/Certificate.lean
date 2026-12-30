import QHD.GoodCharacteristic.Arithmetic
import QHD.GoodCharacteristic.Matrix
import QHD.Geometry.CoreFields

/-! # A single graph-dependent integer for the arithmetic restrictions

This certificate is numerical. It provides all the arithmetic hypotheses
of the good-characteristic argument, not the geometric construction of
logarithmic frames or the proof of the final cohomological inequality.
-/

noncomputable section

namespace QHD.Numerical.Intersection

open QHD.Numerical QHD.Geometry QHD.Geometry.CoreMatching

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Intersection ι)

def goodCharacteristicInteger (extra : ℕ) (W T : ICycle ι) (q : ℤ) : ℤ :=
  q * M.principalBadInteger * M.residueBadInteger extra W T

theorem goodCharacteristicInteger_ne_zero (extra : ℕ) (W T : ICycle ι) {q : ℤ}
    (hq : q ≠ 0) : M.goodCharacteristicInteger extra W T q ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero hq M.principalBadInteger_ne_zero)
    (M.residueBadInteger_ne_zero extra W T)

theorem goodCharacteristicInteger_factors {K : Type*} [Field K]
    (extra : ℕ) (W T : ICycle ι) (q : ℤ)
    (h : (M.goodCharacteristicInteger extra W T q : K) ≠ 0) :
    (q : K) ≠ 0 ∧ (M.principalBadInteger : K) ≠ 0 ∧
      (M.residueBadInteger extra W T : K) ≠ 0 := by
  unfold goodCharacteristicInteger at h
  simp only [Int.cast_mul] at h
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    apply h
    rw [hz, zero_mul, zero_mul]
  · intro hz
    apply h
    rw [hz, mul_zero, zero_mul]
  · intro hz
    apply h
    rw [hz, mul_zero]

/-- The nonzero computation-step residues are among the finitely many
factors, even if we do not choose a specific ordered computation path. -/
theorem residueOver_ne_zero_of_step {K : Type*} [Field K]
    (extra : ℕ) (W T D : ICycle ι) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (h : (M.residueBadInteger extra W T : K) ≠ 0)
    (i : ι) (hi : D i < W i) (hn : (D i : ℚ) ≠ logClass M.canonicalCycle i) :
    M.residueOver K extra i (D i) ≠ 0 := by
  have hDi : 0 ≤ D i := hD i
  have hTi : 0 ≤ T i := hT i
  have hk : ((D i).toNat : ℤ) = D i := Int.toNat_of_nonneg hDi
  have hkr : (D i).toNat < (W i + T i).toNat := by omega
  have hq : ((D i).toNat : ℚ) ≠ logClass M.canonicalCycle i := by
    have he : ((D i).toNat : ℚ) = (D i : ℚ) := by exact_mod_cast hk
    rw [he]
    exact hn
  have hh := M.residueOver_ne_zero_of_residueBadInteger extra W T h i (D i).toNat hkr hq
  rw [hk] at hh
  exact hh

/-- Existence of the numerical certificate for a graph with at least two
nodes. The remaining positive-residue and rationality properties of W
are the characteristic-independent results already in the Giraud proof. -/
theorem exists_good_characteristic_certificate (hc : M.CutConnected)
    (hd : ∀ i, M.entry i i ≤ -2) (hn : TwoNodes M) (extra : ℕ) :
    ∃ (W T : ICycle ι) (x i y : ι) (p q : ℤ),
      M.LeastFeasible (logClass M.canonicalCycle) W ∧
      0 ≤ T ∧ (∀ j, M.irow T j ≤ -max 0 (M.irow W j)) ∧
      CoreChain M x i y p q ∧ 3 ≤ M.valency x ∧ 3 ≤ M.valency y ∧
      0 < q ∧ M.goodCharacteristicInteger extra W T q ≠ 0 := by
  obtain ⟨W,hW,_⟩ := M.giraud_exists (logClass M.canonicalCycle)
  obtain ⟨T,hT,hcor⟩ := M.exists_terminal_correction W
  obtain ⟨x,i,y,p,q,w,hx,hy,hq⟩ := exists_core_chain M hc hd hn
  exact ⟨W,T,x,i,y,p,q,hW,hT,hcor,w,hx,hy,hq,
    M.goodCharacteristicInteger_ne_zero extra W T (ne_of_gt hq)⟩

end QHD.Numerical.Intersection
