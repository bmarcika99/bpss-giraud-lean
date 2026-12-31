import QHD.StacksBridge.FourDegreeEuler
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Comparison after extending the coefficient field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open scoped TensorProduct

universe v

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]

theorem extended_rank (M : ModuleCat.{u} K) (N : ModuleCat.{v} L)
    (h : FiniteDimensional K M) (e : (L ⊗[K] M) ≃ₗ[L] N) :
    FiniteDimensional L N ∧ Module.finrank L N = Module.finrank K M := by
  letI := h
  let b := ((Module.finBasis K M).baseChange L).map e
  exact ⟨Module.Finite.of_basis b, (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)⟩

theorem extended_four (A : ℤ → ModuleCat.{u} K) (B : ℤ → ModuleCat.{v} L)
    (ha : BoundedFour A) (i : ℕ)
    (za : ∀ n : ℤ, n < i → Subsingleton (A n))
    (zb : ∀ n : ℤ, n < i → Subsingleton (B n))
    (e : ∀ q : ℕ, Nonempty ((L ⊗[K] A ((q : ℤ) + i)) ≃ₗ[L] B ((q : ℤ) + i))) :
    BoundedFour B ∧ euler B = euler A := by
  have rank (n : ℤ) :
      FiniteDimensional L (B n) ∧ Module.finrank L (B n) = Module.finrank K (A n) := by
    by_cases h : n < i
    · letI := ha.1 n
      letI := zb n h
      letI : Finite (B n) := Finite.of_subsingleton
      letI : FiniteDimensional L (B n) := Module.Finite.of_finite
      exact ⟨inferInstance, (Module.finrank_zero_iff.mpr (zb n h)).trans
        (Module.finrank_zero_iff.mpr (za n h)).symm⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = (q : ℤ) + i := ⟨(n-i).toNat, by omega⟩
    exact extended_rank _ _ (ha.1 _) (e q).some
  have hd : dimAt B = dimAt A := funext fun n => congrArg Int.ofNat (rank n).2
  refine ⟨⟨fun n => (rank n).1, fun n hn => ?_⟩, by unfold euler; rw [hd]⟩
  letI := ha.1 n
  letI := (rank n).1
  exact Module.finrank_zero_iff.mp
    ((rank n).2.trans (Module.finrank_zero_iff.mpr (ha.2 n hn)))

end QHD.StacksBridge.HodgeComparison
