import QHD.StacksBridge.ProjectionHeight
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Choose

/-! # Polynomial growth on complex affine space

One-variable Liouville bounds the degree on every coordinate line by
the same number. Lagrange interpolation in one more coordinate then
preserves polynomiality in the coordinates already treated.
-/

noncomputable section

open Filter Bornology Asymptotics

namespace QHD.StacksBridge.Analytification

set_option maxHeartbeats 900000

variable {σ : Type} [DecidableEq σ]

def coordinateLine (a : σ → ℂ) (i : σ) (t : ℂ) (j : σ) : ℂ :=
  if j = i then t else a j

theorem eval_univariate_in_coordinate (i : σ) (p : Polynomial ℂ) (x : σ → ℂ) :
    MvPolynomial.eval x (p.eval₂ MvPolynomial.C (MvPolynomial.X i)) = p.eval (x i) := by
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have e : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ :=
    RingHom.ext fun c => MvPolynomial.eval_C c
  rw [e, Polynomial.eval₂_id]

theorem interpolate_line {p : Polynomial ℂ} {n : ℕ} (hp : p.natDegree ≤ n) (z : ℂ) :
    p.eval z = ∑ k ∈ Finset.range (n + 1), p.eval (k : ℂ) *
      (Lagrange.basis (Finset.range (n + 1)) (fun l : ℕ => (l : ℂ)) k).eval z := by
  let s := Finset.range (n + 1)
  let v : ℕ → ℂ := fun k => k
  have hv : Set.InjOn v (s : Set ℕ) := (show Function.Injective v from Nat.cast_injective).injOn
  have hd : p.degree < (s.card : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    change (↑p.natDegree : WithBot ℕ) < ((Finset.range (n + 1)).card : WithBot ℕ)
    simp only [Finset.card_range, Nat.cast_withBot, WithBot.coe_lt_coe]
    exact Nat.lt_succ_of_le hp
  have e := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate hv hd)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at e
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using e

/-- Only the coordinates in s vary. Outside s we prescribe arbitrary values. -/
theorem polynomial_on_slices {f : (σ → ℂ) → ℂ} {n : ℕ}
    (h : ∀ a i, ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧
      (fun t => f (coordinateLine a i t)) = p.eval) (s : Finset σ) :
    ∀ a : σ → ℂ, ∃ P : MvPolynomial σ ℂ, ∀ x : σ → ℂ,
      MvPolynomial.eval x P = f (fun j => if j ∈ s then x j else a j) := by
  induction s using Finset.induction_on with
  | empty =>
    intro a
    exact ⟨MvPolynomial.C (f a), fun x => by simp⟩
  | @insert i s hi ih =>
    intro a
    choose P hP using fun k : ℕ => ih (coordinateLine a i k)
    let L := Lagrange.basis (Finset.range (n + 1)) (fun l : ℕ => (l : ℂ))
    refine ⟨∑ k ∈ Finset.range (n + 1),
      P k * (L k).eval₂ MvPolynomial.C (MvPolynomial.X i), ?_⟩
    intro x
    let b := fun j => if j ∈ s then x j else a j
    obtain ⟨p, hp, he⟩ := h b i
    have e : (fun j => if j ∈ insert i s then x j else a j) =
        coordinateLine b i (x i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [coordinateLine]
      · simp [coordinateLine, hj, b]
    rw [e, congrFun he (x i), interpolate_line hp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ek : (fun j => if j ∈ s then x j else coordinateLine a i k j) =
        coordinateLine b i k := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [coordinateLine, hi]
      · simp [coordinateLine, hj, b]
    rw [map_mul, eval_univariate_in_coordinate, hP, ek, congrFun he (k : ℂ)]

variable [Fintype σ]

theorem coordinateLine_height (a : σ → ℂ) (i : σ) (t : ℂ)
    (ht : projectionHeight a ≤ ‖t‖) : projectionHeight (coordinateLine a i t) ≤ ‖t‖ := by
  refine max_le ((le_max_left _ _).trans ht) ?_
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr
  intro j
  unfold coordinateLine
  split
  · exact le_rfl
  · exact (norm_le_pi_norm a j).trans ((le_max_right _ _).trans ht)

/-- Separate holomorphy suffices, including when there are no coordinates. -/
theorem polynomial_of_power_growth {f : (σ → ℂ) → ℂ}
    (hf : ∀ a i, Differentiable ℂ (fun t => f (coordinateLine a i t)))
    (hg : HasPowerGrowth projectionHeight f) :
    ∃ P : MvPolynomial σ ℂ, ∀ x, MvPolynomial.eval x P = f x := by
  obtain ⟨n, hn⟩ := hg
  have h (a : σ → ℂ) (i : σ) : ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧
      (fun t => f (coordinateLine a i t)) = p.eval := by
    apply (hf a i).exists_eq_polynomial_eval_of_isBigO_pow
    refine isBigO_iff.mpr ⟨1, ?_⟩
    have ht : Tendsto (fun z : ℂ => ‖z‖) (cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop
    filter_upwards [ht.eventually (eventually_ge_atTop (projectionHeight a))] with z hz
    rw [one_mul, norm_pow]
    have h₀ : 0 ≤ projectionHeight (coordinateLine a i z) :=
      (norm_nonneg _).trans (le_max_right _ _)
    exact (hn _).trans (pow_le_pow_left₀ h₀ (coordinateLine_height a i z hz) n)
  obtain ⟨P, hP⟩ := polynomial_on_slices h Finset.univ 0
  exact ⟨P, fun x => by simpa only [Finset.mem_univ, if_true] using hP x⟩

end QHD.StacksBridge.Analytification
