import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.Choose

/-! # Cancelling one denominator for every power

The target ring of functions may have zero divisors. Only the source
is assumed to be a normal Noetherian domain. Work in its fraction field
until the final cancellation in the target.
-/

noncomputable section

namespace QHD.StacksBridge.Analytification

variable {A B : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [CommRing B]

theorem fraction_of_bounded_powers {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    (x c : K) (hc : c ≠ 0) (h : ∀ n : ℕ, ∃ a : A, algebraMap A K a = c * x ^ n) :
    ∃ a : A, algebraMap A K a = x := by
  let s : Set K := Set.range fun n : ℕ => c * x ^ n
  let N := Submodule.span A s
  have hle : N ≤ (Algebra.linearMap A K).range := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨n, rfl⟩
    exact h n
  have hfg : N.FG := Submodule.FG.of_le_of_isNoetherian hle
  have hne : N ≠ ⊥ := by
    have hm : c ∈ N := Submodule.subset_span (show c ∈ s from ⟨0, by simp⟩)
    intro e
    rw [e] at hm
    exact hc (by simpa using hm)
  apply IsIntegrallyClosed.algebraMap_eq_of_integral
  apply isIntegral_of_smul_mem_submodule N hne hfg x
  intro z hz
  change x * z ∈ N
  refine Submodule.span_induction (p := fun y _ => x * y ∈ N) ?_ ?_ ?_ ?_ hz
  · rintro y ⟨n, rfl⟩
    apply Submodule.subset_span
    refine ⟨n + 1, ?_⟩
    change c * x ^ (n + 1) = x * (c * x ^ n)
    rw [pow_succ', mul_left_comm]
  · rw [mul_zero]
    exact N.zero_mem
  · intro y z _ _ hy hz
    rw [mul_add]
    exact N.add_mem hy hz
  · intro a y _ hy
    rw [Algebra.smul_def, mul_left_comm]
    simpa only [Algebra.smul_def] using N.smul_mem a hy

theorem descend_all_powers (j : A →+* B) (hi : Function.Injective j)
    (d : A) (hd : d ≠ 0) (z : B)
    (h : ∀ n : ℕ, ∃ a : A, j a = j d * z ^ n) :
    ∃ a : A, j d * j a = j d * z := by
  choose b hb using h
  have h₁ : j (b 1) = j d * z := by simpa only [pow_one] using hb 1
  have he (n : ℕ) : d * b 1 ^ n = b n * d ^ n := by
    apply hi
    rw [map_mul, map_mul, map_pow, map_pow, h₁, hb n, mul_pow]
    ac_rfl
  let K := FractionRing A
  let ρ := algebraMap A K
  have hρ : Function.Injective ρ := IsFractionRing.injective A K
  have h₀ : ρ d ≠ 0 := fun e => hd (hρ (e.trans (map_zero ρ).symm))
  let x := ρ (b 1) / ρ d
  have hp (n : ℕ) : ∃ a : A, algebraMap A K a = ρ d * x ^ n := by
    refine ⟨b n, ?_⟩
    change ρ (b n) = ρ d * (ρ (b 1) / ρ d) ^ n
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero n h₀)]
    simpa only [map_mul, map_pow] using congrArg ρ (he n).symm
  obtain ⟨a, ha⟩ := fraction_of_bounded_powers (A := A) x (ρ d) h₀ hp
  have e : d * a = b 1 := by
    apply hρ
    rw [map_mul]
    change ρ a = ρ (b 1) / ρ d at ha
    rw [ha, mul_div_cancel₀ _ h₀]
  exact ⟨a, (map_mul j d a).symm.trans ((congrArg j e).trans h₁)⟩

end QHD.StacksBridge.Analytification
