import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Separable
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

/-! # Local holomorphic enumeration of the simple roots of a monic polynomial

Invert (y,t) ↦ (y,P(y,t)) at each simple root. Distinct branches stay
distinct on one common neighbourhood. Counting the roots of the monic
specialization shows that these branches exhaust each nearby fibre.
-/

noncomputable section

open Filter Polynomial
open scoped Topology ContDiff

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem scalar_implicit_branch {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E] {y : E} {t : ℂ}
    (G : E × ℂ → ℂ) (hg : ContDiff ℂ ω G) (h₀ : G (y, t) = 0)
    {c : ℂ} (hc : c ≠ 0) (hd : HasDerivAt (fun z => G (y, z)) c t) :
    ∃ b : E → ℂ, b y = t ∧ DifferentiableAt ℂ b y ∧ ∀ᶠ u in 𝓝 y, G (u, b u) = 0 := by
  let f : E × ℂ → E × ℂ := fun z => (z.1, G z)
  let a := (y, t)
  let B := fderiv ℂ G a
  let T := (ContinuousLinearMap.fst ℂ E ℂ).prod B
  have hb : HasFDerivAt G B a := (hg.differentiable (by simp) a).hasFDerivAt
  have hB (z : ℂ) : B (0, z) = z * c := by
    have e := (hb.comp t (hasFDerivAt_prodMk_right y t)).unique hd.hasFDerivAt
    exact DFunLike.congr_fun e z
  have hi : Function.Injective T.toLinearMap := by
    intro x w he
    have h : T (x - w) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr he
    apply sub_eq_zero.mp
    have h₁ : (x - w).1 = 0 := congrArg Prod.fst h
    have h₂ : B (x - w) = 0 := congrArg Prod.snd h
    have e : x - w = (0, (x - w).2) := Prod.ext h₁ rfl
    have h₃ : (x - w).2 * c = 0 := (hB _).symm.trans ((congrArg B e.symm).trans h₂)
    exact Prod.ext h₁ ((mul_eq_zero.mp h₃).resolve_right hc)
  let L := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have jac : HasFDerivAt f (L : E × ℂ →L[ℂ] E × ℂ) a := hasFDerivAt_fst.prodMk hb
  have hf : ContDiffAt ℂ ω f a := (contDiff_fst.prodMk hg).contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := ne_of_beq_false rfl
  let e := hf.toOpenPartialHomeomorph f jac hn
  have ha : a ∈ e.source := hf.mem_toOpenPartialHomeomorph_source jac hn
  let s : E → E × ℂ := fun u => (u, 0)
  have hs : DifferentiableAt ℂ s y := differentiableAt_id.prodMk (differentiableAt_const _)
  have he : s y = f a := Prod.ext rfl h₀.symm
  have hinv : ContDiffAt ℂ ω e.symm (f a) := hf.to_localInverse jac hn
  have hit : s y ∈ e.target := he.symm ▸ e.map_source ha
  rw [← he] at hinv
  refine ⟨fun u => (e.symm (s u)).2, ?_, ((hinv.differentiableAt (by simp)).comp y hs).snd, ?_⟩
  · change (e.symm (s y)).2 = t
    rw [he]
    exact congrArg Prod.snd (e.left_inv ha)
  · filter_upwards [hs.continuousAt.eventually (e.open_target.mem_nhds hit)] with u hu
    have hr : f (e.symm (s u)) = s u := e.right_inv hu
    have h₁ : (e.symm (s u)).1 = u := congrArg Prod.fst hr
    have h₂ : G (e.symm (s u)) = 0 := congrArg Prod.snd hr
    exact (congrArg G (show (u, (e.symm (s u)).2) = e.symm (s u) from
      Prod.ext h₁.symm rfl)).trans h₂

variable {σ : Type} [Fintype σ]

theorem contDiff_projection_polynomial (P : MvPolynomial σ ℂ) :
    ContDiff ℂ ω (fun u => MvPolynomial.eval u P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add P Q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X P i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℂ (fun _ : σ => ℂ) i)

def fibrePolynomial (P : Polynomial (MvPolynomial σ ℂ)) (w : (σ → ℂ) × ℂ) : ℂ :=
  P.eval₂ (MvPolynomial.eval w.1) w.2

theorem contDiff_fibrePolynomial (P : Polynomial (MvPolynomial σ ℂ)) :
    ContDiff ℂ ω (fibrePolynomial P) := by
  unfold fibrePolynomial
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [eval₂_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval₂_monomial]
    exact ((contDiff_projection_polynomial a).comp contDiff_fst).mul (contDiff_snd.pow n)

theorem simple_root_branch (P : Polynomial (MvPolynomial σ ℂ)) (y : σ → ℂ)
    (hs : (P.map (MvPolynomial.eval y)).Separable) (t : ℂ)
    (ht : (P.map (MvPolynomial.eval y)).eval t = 0) :
    ∃ b : (σ → ℂ) → ℂ, b y = t ∧ DifferentiableAt ℂ b y ∧
      ∀ᶠ u in 𝓝 y, (P.map (MvPolynomial.eval u)).eval (b u) = 0 := by
  let p := P.map (MvPolynomial.eval y)
  have hn : p.derivative.eval t ≠ 0 := by
    have h := hs.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := t) (by rwa [eval₂_id])
    rwa [eval₂_id] at h
  have he : (fun z => fibrePolynomial P (y, z)) = fun z => p.eval z :=
    funext fun z => by rw [Polynomial.eval_map] <;> rfl
  have hd : HasDerivAt (fun z => fibrePolynomial P (y, z)) (p.derivative.eval t) t := by
    rw [he]
    exact p.hasDerivAt t
  obtain ⟨b, hb, db, eb⟩ := scalar_implicit_branch (fibrePolynomial P)
    (contDiff_fibrePolynomial P) (by simpa only [fibrePolynomial, Polynomial.eval_map] using ht) hn hd
  refine ⟨b, hb, db, ?_⟩
  filter_upwards [eb] with u hu
  rw [Polynomial.eval_map]
  exact hu

theorem list_simple_roots (p : Polynomial ℂ) (hs : p.Separable) {m : ℕ}
    (hm : p.natDegree = m) : ∃ t : Fin m → ℂ, Function.Injective t ∧ ∀ i, p.eval (t i) = 0 := by
  classical
  let s := p.roots.toFinset
  have hc : Fintype.card ↥s = m := by
    dsimp only [s]
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hm]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h), fun i => ?_⟩
  exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)

theorem exhaust_simple_roots (p : Polynomial ℂ) (hn : p ≠ 0) {m : ℕ}
    (hm : p.natDegree = m) (t : Fin m → ℂ) (hi : Function.Injective t)
    (ht : ∀ i, p.eval (t i) = 0) {z : ℂ} (hz : p.eval z = 0) : ∃ i, t i = z := by
  classical
  have h : Finset.univ.image t ⊆ p.roots.toFinset := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (ht i))
  have he : Finset.univ.image t = p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le h
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin, ← hm]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  have hz' : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr hz)
  rw [← he] at hz'
  obtain ⟨i, _, e⟩ := Finset.mem_image.mp hz'
  exact ⟨i, e⟩

theorem local_root_enumeration (P : Polynomial (MvPolynomial σ ℂ)) (hp : P.Monic)
    (y : σ → ℂ) (hs : (P.map (MvPolynomial.eval y)).Separable) :
    ∃ b : Fin P.natDegree → (σ → ℂ) → ℂ, (∀ i, DifferentiableAt ℂ (b i) y) ∧
      ∀ᶠ u in 𝓝 y, Function.Injective (fun i => b i u) ∧
        (∀ i, P.eval₂ (MvPolynomial.eval u) (b i u) = 0) ∧
        ∀ z, P.eval₂ (MvPolynomial.eval u) z = 0 → ∃ i, b i u = z := by
  classical
  obtain ⟨t, hi, ht⟩ := list_simple_roots _ hs (hp.natDegree_map _)
  choose b hb db eb using fun i => simple_root_branch P y hs (t i) (ht i)
  have pair (i j : Fin P.natDegree) : ∀ᶠ u in 𝓝 y, b i u = b j u → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hn : b i y - b j y ≠ 0 := by
      rw [hb, hb]
      exact sub_ne_zero.mpr (fun e => h (hi e))
    filter_upwards [((db i).continuousAt.sub (db j).continuousAt).eventually_ne hn] with u hu
    exact fun e => (hu (sub_eq_zero.mpr e)).elim
  have hinj : ∀ᶠ u in 𝓝 y, ∀ i j, b i u = b j u → i = j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (pair i)
  refine ⟨b, db, ?_⟩
  filter_upwards [hinj, Filter.eventually_all.mpr eb] with u hu h
  have h' : Function.Injective (fun i => b i u) := fun i j he => hu i j he
  refine ⟨h', fun i => by rw [← Polynomial.eval_map]; exact h i, fun z hz => ?_⟩
  rw [← Polynomial.eval_map] at hz
  exact exhaust_simple_roots _ (hp.map (MvPolynomial.eval u)).ne_zero
    (hp.natDegree_map _) _ h' h hz

end QHD.StacksBridge.Analytification
