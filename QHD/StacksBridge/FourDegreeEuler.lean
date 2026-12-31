import QHD.Geometry.ExactDimensions

/-! # The finite Euler calculation for complexes on a surface -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open QHD.Geometry

variable {K : Type u} [Field K]

def BoundedFour (A : ℤ → ModuleCat.{u} K) : Prop :=
  (∀ n, FiniteDimensional K (A n)) ∧
  ∀ n, n < 0 ∨ 4 < n → Subsingleton (A n)

def dimAt (A : ℤ → ModuleCat.{u} K) (n : ℤ) : ℤ := Module.finrank K (A n)

def euler (A : ℤ → ModuleCat.{u} K) : ℤ :=
  dimAt A 0 - dimAt A 1 + dimAt A 2 - dimAt A 3 + dimAt A 4

theorem transport_four {A B : ℤ → ModuleCat.{u} K} (h : BoundedFour A)
    (e : ∀ n, A n ≃ₗ[K] B n) : BoundedFour B ∧ euler B = euler A := by
  have hd : dimAt B = dimAt A :=
    funext fun n => congrArg Int.ofNat (e n).finrank_eq.symm
  refine ⟨⟨fun n => ?_, fun n hn => ?_⟩, by unfold euler; rw [hd]⟩
  · letI := h.1 n
    exact Module.Finite.equiv (e n)
  · exact ⟨fun _ _ => (e n).symm.injective ((h.2 n hn).elim _ _)⟩

def imageDim {M N : ModuleCat.{u} K} (f : M →ₗ[K] N) : ℤ :=
  Module.finrank K (LinearMap.range f)

theorem image_zero {M N : ModuleCat.{u} K} (f : M →ₗ[K] N)
    (h : Subsingleton M ∨ Subsingleton N) : imageDim f = 0 := by
  have hz : ∀ x, f x = 0 := by
    intro x
    rcases h with h | h
    · exact (congrArg f (h.elim x 0)).trans (map_zero f)
    · exact h.elim _ _
  exact QHD.Geometry.image_zero f hz

theorem rank_balance {M N P : ModuleCat.{u} K} [FiniteDimensional K N]
    (f : M →ₗ[K] N) (g : N →ₗ[K] P) (h : Function.Exact f g) :
    imageDim f + imageDim g = (Module.finrank K N : ℤ) := by
  unfold imageDim
  exact_mod_cast exactAt_rank_add (exact_at_of_function h)

/-- The connecting ranks cancel in consecutive degrees. Finiteness and
both vanishing bounds for the middle object follow from exactness. -/
theorem exact_four {A B C : ℤ → ModuleCat.{u} K}
    (f : ∀ n, A n →ₗ[K] B n) (g : ∀ n, B n →ₗ[K] C n)
    (d : ∀ n, C n →ₗ[K] A (n+1))
    (fg : ∀ n, Function.Exact (f n) (g n))
    (gd : ∀ n, Function.Exact (g n) (d n))
    (df : ∀ n, Function.Exact (d n) (f (n+1)))
    (ha : BoundedFour A) (hc : BoundedFour C) :
    BoundedFour B ∧ euler B = euler A + euler C := by
  have hb : BoundedFour B := by
    constructor
    · intro n
      letI := ha.1 n
      letI := hc.1 n
      exact finite_middle (exact_at_of_function (fg n))
    · intro n hn
      have hz (x : B n) : x = 0 := by
        obtain ⟨y, rfl⟩ := (fg n x).mp ((hc.2 n hn).elim _ _)
        rw [(ha.2 n hn).elim y 0, map_zero]
      exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  let r (i : ℤ) := imageDim (d i)
  have step (n : ℤ) :
      dimAt B n + r (n-1) + r n = dimAt A n + dimAt C n := by
    letI := ha.1 n
    letI := hb.1 n
    letI := hc.1 n
    have left (i : ℤ) : r i + imageDim (f (i+1)) = dimAt A (i+1) := by
      letI := ha.1 (i+1)
      exact rank_balance _ _ (df i)
    have h₁ := left (n-1)
    rw [sub_add_cancel] at h₁
    have h₂ : imageDim (f n) + imageDim (g n) = dimAt B n := rank_balance _ _ (fg n)
    have h₃ : imageDim (g n) + r n = dimAt C n := rank_balance _ _ (gd n)
    omega
  refine ⟨hb, ?_⟩
  have lo : r (-1) = 0 := image_zero (d (-1)) (.inl (hc.2 (-1) (by decide)))
  have hi : r 4 = 0 := image_zero (d 4) (.inr (ha.2 5 (by decide)))
  have h₀ := step 0
  have h₁ := step 1
  have h₂ := step 2
  have h₃ := step 3
  have h₄ := step 4
  norm_num at h₀ h₁ h₂ h₃ h₄
  unfold euler
  omega

/-- A sheaf in cohomological degree i contributes with sign (-1)^i. -/
theorem shifted_sum (a : ℤ → ℤ) (b : ℕ → ℤ) (i : ℕ) (hi : i ≤ 2)
    (hz : ∀ n : ℤ, n < i ∨ 2 < n - i → a n = 0)
    (he : ∀ q : ℕ, a ((q : ℤ) + i) = b q) :
    a 0 - a 1 + a 2 - a 3 + a 4 = (-1 : ℤ)^i * (b 0 - b 1 + b 2) := by
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  interval_cases i
  · have h₃ := hz 3 (by decide)
    have h₄ := hz 4 (by decide)
    norm_num at h₀ h₁ h₂ ⊢
    omega
  · have h₃ := hz 0 (by decide)
    have h₄ := hz 4 (by decide)
    norm_num at h₀ h₁ h₂ ⊢
    omega
  · have h₃ := hz 0 (by decide)
    have h₄ := hz 1 (by decide)
    norm_num at h₀ h₁ h₂ ⊢
    omega

end QHD.StacksBridge.HodgeComparison
