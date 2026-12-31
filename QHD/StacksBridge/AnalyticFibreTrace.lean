import QHD.StacksBridge.PrincipalGrowth
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Traces on the open set where a projection has local inverse branches

The enumeration may change on every neighbourhood. Only the sum of
the values on a fibre is used globally. The branch polynomial squared
clears every trace, independently of the size of the function.
-/

noncomputable section

open Filter
open scoped Topology

namespace QHD.StacksBridge.Analytification

set_option maxHeartbeats 1200000

variable {ι σ : Type} {m : ℕ} (π : ι → σ → ℂ)

def ListsFibre (y : σ → ℂ) (e : Fin m → ι) : Prop :=
  Function.Injective e ∧ (∀ i, π (e i) = y) ∧ ∀ x, π x = y → ∃ i, e i = x

theorem fibre_sum_independent {y : σ → ℂ} {e b : Fin m → ι}
    (he : ListsFibre π y e) (hb : ListsFibre π y b) (f : ι → ℂ) :
    ∑ i, f (e i) = ∑ i, f (b i) := by
  choose r hr using fun i => hb.2.2 (e i) (he.2.1 i)
  refine Finset.sum_bij (fun i _ => r i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i _ j _ hij
    exact he.1 ((hr i).symm.trans ((congrArg b hij).trans (hr j)))
  · intro j _
    obtain ⟨i, hi⟩ := he.2.2 (b j) (hb.2.1 j)
    exact ⟨i, Finset.mem_univ i, hb.1 ((hr i).trans hi)⟩
  · intro i _
    exact congrArg f (hr i).symm

def fibreTrace (m : ℕ) (f : ι → ℂ) (y : σ → ℂ) : ℂ := by
  classical
  exact if h : ∃ e : Fin m → ι, ListsFibre π y e then ∑ i, f (h.choose i) else 0

theorem fibreTrace_eq {y : σ → ℂ} {e : Fin m → ι} (he : ListsFibre π y e) (f : ι → ℂ) :
    fibreTrace π m f y = ∑ i, f (e i) := by
  classical
  have h : ∃ b : Fin m → ι, ListsFibre π y b := ⟨e, he⟩
  rw [fibreTrace, dif_pos h]
  exact fibre_sum_independent π h.choose_spec he f

variable [Fintype σ]

theorem fibreTrace_growth (m : ℕ) {f : ι → ℂ}
    (hg : HasPowerGrowth (fun x => projectionHeight (π x)) f) :
    HasPowerGrowth projectionHeight (fibreTrace π m f) := by
  classical
  obtain ⟨n, hn⟩ := hg
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (m : ℝ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + n, fun y => ?_⟩
  have hy : 2 ≤ projectionHeight y := le_max_left _ _
  have hy₀ : 0 ≤ projectionHeight y := (norm_nonneg y).trans (le_max_right _ _)
  by_cases h : ∃ e : Fin m → ι, ListsFibre π y e
  · obtain ⟨e, he⟩ := h
    rw [fibreTrace_eq π he, pow_add]
    calc
      _ ≤ ∑ i, ‖f (e i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, projectionHeight y ^ n := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (hn (e i)).trans (by
          change projectionHeight (π (e i)) ^ n ≤ projectionHeight y ^ n
          rw [he.2.1 i])
      _ = (m : ℝ) * projectionHeight y ^ n := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hk.le.trans (pow_le_pow_left₀ (by norm_num) hy k)) (pow_nonneg hy₀ n)
  · rw [fibreTrace, dif_neg h, norm_zero]
    exact pow_nonneg hy₀ _

/-- Differentiability of the branches tested on regular coordinates. -/
def HasCoordinateSheets {A : Type} [CommRing A] (v : ι → A →+* ℂ)
    (D : MvPolynomial σ ℂ) (m : ℕ) : Prop :=
  ∀ y, MvPolynomial.eval y D ≠ 0 →
    ∃ b : Fin m → (σ → ℂ) → ι,
      (∀ᶠ u in 𝓝 y, ListsFibre π u (fun i => b i u)) ∧
      ∀ i (a : A), DifferentiableAt ℂ (fun u => v (b i u) a) y

/-- Local inverse branches on the principal open D ≠ 0. Holomorphy
of a branch is tested on the given ring of scalar functions. -/
def HasLocalSheets (D : MvPolynomial σ ℂ) (m : ℕ) (S : Subring (ι → ℂ)) : Prop :=
  ∀ y, MvPolynomial.eval y D ≠ 0 →
    ∃ b : Fin m → (σ → ℂ) → ι,
      (∀ᶠ u in 𝓝 y, ListsFibre π u (fun i => b i u)) ∧
      ∀ i f, f ∈ S → DifferentiableAt ℂ (fun u => f (b i u)) y

theorem list_of_local_sheets {D : MvPolynomial σ ℂ} {S : Subring (ι → ℂ)}
    (hs : HasLocalSheets π D m S) (y : σ → ℂ) (hy : MvPolynomial.eval y D ≠ 0) :
    ∃ e : Fin m → ι, ListsFibre π y e := by
  obtain ⟨b, hb, _⟩ := hs y hy
  exact ⟨_, hb.self_of_nhds⟩

theorem fibreTrace_polynomial {D : MvPolynomial σ ℂ} {S : Subring (ι → ℂ)}
    (hs : HasLocalSheets π D m S) {f : ι → ℂ} (hf : f ∈ S)
    (hg : HasPowerGrowth (fun x => projectionHeight (π x)) f) :
    ∃ P : MvPolynomial σ ℂ, ∀ y,
      MvPolynomial.eval y P = MvPolynomial.eval y D ^ 2 * fibreTrace π m f y := by
  classical
  apply polynomial_after_clearing D (fibreTrace_growth π m hg)
  intro a j t ht
  let L := coordinateLine a j
  obtain ⟨b, hb, hd⟩ := hs (L t) ht
  have hl : DifferentiableAt ℂ L t := by
    refine differentiableAt_pi.mpr fun k => ?_
    by_cases h : k = j
    · simp only [L, coordinateLine, if_pos h]
      exact differentiableAt_id
    · simp only [L, coordinateLine, if_neg h]
      exact differentiableAt_const _
  have hsum : DifferentiableAt ℂ (fun u => ∑ i, f (b i (L u))) t :=
    DifferentiableAt.fun_sum fun i _ => (hd i f hf).comp t hl
  refine (hsum.hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt
  filter_upwards [hl.continuousAt.eventually hb] with u hu
  exact fibreTrace_eq π hu f

end QHD.StacksBridge.Analytification
