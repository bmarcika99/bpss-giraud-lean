import QHD.StacksBridge.AnalyticFibreTrace
import QHD.StacksBridge.PrimitiveFibreCharacters
import QHD.StacksBridge.SimpleRootBranches
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Local sheets of a finite projection to affine space

On the open where the common denominator is invertible, a character
is uniquely specified by the value of the primitive element. Use the
local roots to construct points. Every regular coordinate is a quotient
of polynomial expressions along these roots.
-/

noncomputable section

open Filter Polynomial
open scoped Topology ContDiff

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000

variable {ι σ A : Type} [Fintype σ] [CommRing A] [IsDomain A]
    (v : ι → A →+* ℂ) (g : MvPolynomial σ ℂ →+* A)

theorem evaluate_primitive_coordinate (a x : A) (d : MvPolynomial σ ℂ)
    (P : Polynomial (MvPolynomial σ ℂ)) (h : P.eval₂ g a = g d * x)
    (w : ι) (u : σ → ℂ) (hw : ∀ q, v w (g q) = MvPolynomial.eval u q)
    (hd : MvPolynomial.eval u d ≠ 0) :
    v w x = P.eval₂ (MvPolynomial.eval u) (v w a) / MvPolynomial.eval u d := by
  have he : (v w).comp g = MvPolynomial.eval u := RingHom.ext hw
  apply (eq_div_iff hd).mpr
  rw [← he, ← Polynomial.hom_eval₂, h, map_mul, RingHom.comp_apply, mul_comm]

theorem finite_projection_sheets (hi : Function.Injective g) (hg : g.Finite)
    (hc : ∀ (c : ℂ) w, v w (g (MvPolynomial.C c)) = c)
    (hv : ∀ x y, (∀ a, v x a = v y a) → x = y)
    (hl : ∀ (u : σ → ℂ) (φ : A →+* ℂ), (∀ q, φ (g q) = MvPolynomial.eval u q) →
      ∃ w, v w = φ) :
    ∃ (D : MvPolynomial σ ℂ) (m : ℕ), D ≠ 0 ∧
      HasCoordinateSheets (projectedPoint v g) v D m := by
  classical
  let R := MvPolynomial σ ℂ
  letI : Algebra R A := g.toAlgebra
  letI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hi
  letI : Module.Finite R A := hg
  obtain ⟨a, d, hd, h⟩ := exists_integral_primitive R A
  let P := minpoly R a
  have hp : P.Monic := minpoly.monic (IsIntegral.of_finite R a)
  obtain ⟨D, hD, hsep⟩ := primitive_separable_locus (F := ℂ) a d hd h
  refine ⟨D, P.natDegree, hD, ?_⟩
  let π := projectedPoint v g
  have over (u : σ → ℂ) (x : ι) (hx : π x = u) (q : R) : v x (g q) = MvPolynomial.eval u q :=
    hx ▸ (eval_projectedPoint v g hc x q).symm
  have root (u : σ → ℂ) (x : ι) (hx : π x = u) :
      P.eval₂ (MvPolynomial.eval u) (v x a) = 0 := by
    have e : (v x).comp g = MvPolynomial.eval u := RingHom.ext (over u x hx)
    have h₀ : P.eval₂ g a = 0 := minpoly.aeval R a
    rw [← e, ← Polynomial.hom_eval₂, h₀, map_zero]
  have lift (u : σ → ℂ) (hu : MvPolynomial.eval u d ≠ 0) (z : ℂ)
      (hz : P.eval₂ (MvPolynomial.eval u) z = 0) : ∃ w, π w = u ∧ v w a = z := by
    obtain ⟨φ, hφ, ha⟩ := character_of_primitive_root a d h (MvPolynomial.eval u) hu z hz
    obtain ⟨w, hw⟩ := hl u φ hφ
    refine ⟨w, ?_, (DFunLike.congr_fun hw a).trans ha⟩
    funext j
    change v w (g (MvPolynomial.X j)) = u j
    rw [hw]
    exact (hφ (MvPolynomial.X j)).trans (MvPolynomial.eval_X (f := u) j)
  have unique (u : σ → ℂ) (hu : MvPolynomial.eval u d ≠ 0) (x y : ι)
      (hx : π x = u) (hy : π y = u) (he : v x a = v y a) : x = y := by
    apply hv
    intro b
    obtain ⟨Q, hQ⟩ := h b
    rw [evaluate_primitive_coordinate v g a b d Q hQ x u (over u x hx) hu,
      evaluate_primitive_coordinate v g a b d Q hQ y u (over u y hy) hu, he]
  intro y hy
  obtain ⟨hdy, hsy⟩ := hsep (MvPolynomial.eval y) hy
  obtain ⟨b, db, eb⟩ := local_root_enumeration P hp y hsy
  have near : ∀ᶠ u in 𝓝 y, MvPolynomial.eval u d ≠ 0 :=
    (contDiff_projection_polynomial d).continuous.continuousAt.eventually_ne hdy
  have choosePoint (i : Fin P.natDegree) (u : σ → ℂ) :
      ∃ w, MvPolynomial.eval u d ≠ 0 → P.eval₂ (MvPolynomial.eval u) (b i u) = 0 →
        π w = u ∧ v w a = b i u := by
    by_cases hw : MvPolynomial.eval u d ≠ 0 ∧ P.eval₂ (MvPolynomial.eval u) (b i u) = 0
    · obtain ⟨w, ew⟩ := lift u hw.1 _ hw.2
      exact ⟨w, fun _ _ => ew⟩
    · obtain ⟨w, _⟩ := lift y hdy _ (eb.self_of_nhds.2.1 i)
      exact ⟨w, fun h₁ h₂ => (hw ⟨h₁, h₂⟩).elim⟩
  choose w hw using choosePoint
  refine ⟨w, ?_, ?_⟩
  · filter_upwards [near, eb] with u hu eu
    have e (i : Fin P.natDegree) := hw i u hu (eu.2.1 i)
    refine ⟨fun i j he => eu.1 ((e i).2.symm.trans
      ((congrArg (fun x => v x a) he).trans (e j).2)), fun i => (e i).1, ?_⟩
    intro x hx
    obtain ⟨i, hi⟩ := eu.2.2 _ (root u x hx)
    exact ⟨i, unique u hu _ x (e i).1 hx ((e i).2.trans hi)⟩
  · intro i x
    obtain ⟨Q, hQ⟩ := h x
    have num : DifferentiableAt ℂ (fun u => fibrePolynomial Q (u, b i u)) y :=
      ((contDiff_fibrePolynomial Q).differentiable (by simp) _).comp y
        (differentiableAt_id.prodMk (db i))
    have den : DifferentiableAt ℂ (fun u => MvPolynomial.eval u d) y :=
      (contDiff_projection_polynomial d).differentiable (by simp) _
    have hinv : DifferentiableAt ℂ
        (fun u : σ → ℂ => (MvPolynomial.eval u d)⁻¹) y :=
      DifferentiableAt.inv (𝕜 := ℂ) (h := fun u : σ → ℂ => MvPolynomial.eval u d)
        (z := y) den hdy
    have hquot : DifferentiableAt ℂ
        (fun u : σ → ℂ => fibrePolynomial Q (u, b i u) / MvPolynomial.eval u d) y := by
      simp only [div_eq_mul_inv]
      exact DifferentiableAt.mul (𝕜 := ℂ) num hinv
    apply hquot.congr_of_eventuallyEq
    filter_upwards [near, eb] with u hu eu
    obtain ⟨e, e'⟩ := hw i u hu (eu.2.1 i)
    change v (w i u) x = Q.eval₂ (MvPolynomial.eval u) (b i u) / MvPolynomial.eval u d
    rw [evaluate_primitive_coordinate v g a x d Q hQ _ u (over u _ e) hu, e']

end QHD.StacksBridge.Analytification
