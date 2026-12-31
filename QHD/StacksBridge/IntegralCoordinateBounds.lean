import QHD.StacksBridge.ProjectionHeight
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Tactic.Choose

/-! # Growth in the coordinates of a finite projection

Evaluate a monic equation at each complex character. Cauchy's bound
controls its roots by a power of the same height as its coefficients.
-/

noncomputable section

namespace QHD.StacksBridge.Analytification

open scoped NNReal

theorem norm_le_of_monic_root {P : Polynomial ℂ} (hm : P.Monic) {a : ℂ} (ha : P.IsRoot a)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ i < P.natDegree, ‖P.coeff i‖ ≤ B) :
    ‖a‖ ≤ B + 1 := by
  let b : ℝ≥0 := ⟨B, hB⟩
  have hs : (Finset.range P.natDegree).sup (fun i => ‖P.coeff i‖₊) ≤ b := by
    refine Finset.sup_le fun i hi => ?_
    exact h i (Finset.mem_range.mp hi)
  have hc : P.cauchyBound ≤ b + 1 := by
    rw [Polynomial.cauchyBound, hm.leadingCoeff, nnNorm_one, div_one]
    exact add_le_add hs (le_refl 1)
  have hx : ‖a‖₊ ≤ b + 1 := (ha.norm_lt_cauchyBound hm.ne_zero).le.trans hc
  exact NNReal.coe_le_coe.mpr hx

section Integral

variable {ι R A : Type} [CommRing R] [CommRing A]
  (H : ι → ℝ) (hH : ∀ x, 2 ≤ H x) (v : ι → A →+* ℂ)

include hH in
theorem growth_of_integral_element (g : R →+* A)
    (hg : ∀ b : R, HasPowerGrowth H (fun x => v x (g b)))
    (a : A) (ha : g.IsIntegralElem a) :
    HasPowerGrowth H (fun x => v x a) := by
  classical
  obtain ⟨P, hm, he⟩ := ha
  have coeff (i : ℕ) : ∃ n : ℕ, ∀ x, ‖v x (g (P.coeff i))‖ ≤ H x ^ n := hg _
  choose n hn using coeff
  let m := (Finset.range P.natDegree).sup n
  refine ⟨m + 1, ?_⟩
  intro x
  let ρ := (v x).comp g
  have root : (P.map ρ).IsRoot (v x a) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ P g (v x) a).symm.trans
      ((congrArg (v x) he).trans (map_zero (v x)))
  have h₁ : 1 ≤ H x := le_trans (by norm_num : (1 : ℝ) ≤ 2) (hH x)
  have hc (i : ℕ) (hi : i < (P.map ρ).natDegree) :
      ‖(P.map ρ).coeff i‖ ≤ H x ^ m := by
    rw [hm.natDegree_map ρ] at hi
    rw [Polynomial.coeff_map]
    exact (hn i x).trans (pow_le_pow_right₀ h₁ (Finset.le_sup (f := n) (Finset.mem_range.mpr hi)))
  have hB := pow_nonneg (zero_le_one.trans h₁) m
  refine (norm_le_of_monic_root (hm.map ρ) root hB hc).trans ?_
  calc
    H x ^ m + 1 ≤ H x ^ m + H x ^ m := add_le_add (le_refl _) (one_le_pow₀ h₁)
    _ = H x ^ m * 2 := (mul_two _).symm
    _ ≤ H x ^ (m + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (hH x) hB

variable {σ : Type}

include hH in
theorem growth_of_polynomial_coordinates (g : MvPolynomial σ ℂ →+* A)
    (hc : ∀ (c : ℂ) x, v x (g (MvPolynomial.C c)) = c)
    (hx : ∀ (i : σ) x, ‖v x (g (MvPolynomial.X i))‖ ≤ H x)
    (P : MvPolynomial σ ℂ) : HasPowerGrowth H (fun x => v x (g P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, fun x => ?_⟩
    change ‖v x (g (MvPolynomial.C c))‖ ≤ H x ^ n
    rw [hc]
    exact hn.le.trans (pow_le_pow_left₀ (by norm_num) (hH x) n)
  | add P Q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨max m n + 1, fun x => ?_⟩
    change ‖v x (g (P + Q))‖ ≤ H x ^ (max m n + 1)
    rw [map_add, map_add]
    exact power_bound_add (hH x) (hm x) (hn x)
  | mul_X P i hp =>
    obtain ⟨m, hm⟩ := hp
    refine ⟨m + 1, fun x => ?_⟩
    change ‖v x (g (P * MvPolynomial.X i))‖ ≤ H x ^ (m + 1)
    rw [map_mul, map_mul]
    exact power_bound_mul (hm x)
      (show ‖v x (g (MvPolynomial.X i))‖ ≤ H x ^ 1 by rw [pow_one]; exact hx i x)

end Integral

def projectedPoint {ι σ A : Type} [CommRing A] (v : ι → A →+* ℂ)
    (g : MvPolynomial σ ℂ →+* A) (x : ι) (i : σ) : ℂ :=
  v x (g (MvPolynomial.X i))

theorem eval_projectedPoint {ι σ A : Type} [CommRing A] (v : ι → A →+* ℂ)
    (g : MvPolynomial σ ℂ →+* A) (hc : ∀ (c : ℂ) x, v x (g (MvPolynomial.C c)) = c)
    (x : ι) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval (projectedPoint v g x) P = v x (g P) := by
  have e : MvPolynomial.eval (projectedPoint v g x) = (v x).comp g := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (MvPolynomial.eval_C (f := projectedPoint v g x) c).trans (hc c x).symm
    · intro i
      exact MvPolynomial.eval_X (f := projectedPoint v g x) i
  exact DFunLike.congr_fun e P

theorem regular_growth_of_finite_projection {ι σ A : Type} [Fintype σ] [CommRing A]
    (v : ι → A →+* ℂ) (g : MvPolynomial σ ℂ →+* A) (hg : g.Finite)
    (hc : ∀ (c : ℂ) x, v x (g (MvPolynomial.C c)) = c) (a : A) :
    HasPowerGrowth (fun x => projectionHeight (projectedPoint v g x))
      (fun x => v x a) := by
  let u (x : ι) (i : σ) := v x (g (MvPolynomial.X i))
  let H (x : ι) := projectionHeight (u x)
  have hH (x : ι) : 2 ≤ H x := le_max_left _ _
  have hx (i : σ) (x : ι) : ‖v x (g (MvPolynomial.X i))‖ ≤ H x :=
    (norm_le_pi_norm (u x) i).trans (le_max_right _ _)
  exact growth_of_integral_element H hH v g
    (growth_of_polynomial_coordinates H hH v g hc hx) a (hg.to_isIntegral a)

end QHD.StacksBridge.Analytification
