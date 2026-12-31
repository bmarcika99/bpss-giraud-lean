import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! # Vanishing along a commuting pencil

Let A and B be commuting operators of degree one. Assume A and
every B − zA are eventually surjective, with a bound depending on z.
On a tail of minimum dimension A is invertible. An eigenvector of
A⁻¹B would propagate to a nonzero kernel of B − zA on that tail.
-/

noncomputable section

open CategoryTheory Module

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

theorem finite_middle {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module ℂ A] [Module ℂ B] [Module ℂ C] (f : A →ₗ[ℂ] B) (g : B →ₗ[ℂ] C)
    (h : Function.Exact f g) (ha : FiniteDimensional ℂ A) (hc : FiniteDimensional ℂ C) :
    FiniteDimensional ℂ B := by
  letI := ha
  letI := hc
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective
    g.range_rangeRestrict
  apply Module.Finite.of_surjective (f.coprod s)
  intro x
  let y := g.rangeRestrict x
  have he : g (s y) = g x :=
    congrArg Subtype.val (show g.rangeRestrict (s y) = y from LinearMap.congr_fun hs y)
  obtain ⟨a,ha⟩ := (h (x - s y)).mp (by rw [map_sub, he, sub_self])
  exact ⟨(a,y), show f a + s y = x by rw [ha, sub_add_cancel]⟩

variable (E : ℕ → ModuleCat.{0} ℂ) (A B : ∀ n : ℕ, E n →ₗ[ℂ] E (n+1))

theorem pencil_stable_rank (h : ∀ n, FiniteDimensional ℂ (E n))
    (ha : ∃ N : ℕ, ∀ n, N ≤ n → Function.Surjective (A n)) :
    ∃ m : ℕ, ∀ n, m ≤ n → Function.Bijective (A n) ∧
      finrank ℂ (E n) = finrank ℂ (E (n+1)) := by
  classical
  letI : ∀ n, FiniteDimensional ℂ (E n) := h
  obtain ⟨N,hN⟩ := ha
  let d (n : ℕ) := finrank ℂ (E n)
  have ex : ∃ k : ℕ, ∃ n, N ≤ n ∧ d n = k := ⟨d N,N,le_rfl,rfl⟩
  obtain ⟨m,hm,em⟩ := Nat.find_spec ex
  have step (n : ℕ) (hn : N ≤ n) : d (n+1) ≤ d n := by
    have e := (A n).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (hN n hn), finrank_top] at e
    unfold d
    omega
  have low (n : ℕ) (hn : N ≤ n) : d m ≤ d n :=
    em.le.trans (Nat.find_min' ex ⟨n,hn,rfl⟩)
  have rank (n : ℕ) (hn : m ≤ n) : d n = d m := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact le_antisymm ((step k (hm.trans hk)).trans ih.le) (low (k+1) (by omega))
  refine ⟨m,fun n hn => ?_⟩
  have e : finrank ℂ (E n) = finrank ℂ (E (n+1)) :=
    (rank n hn).trans (rank (n+1) (by omega)).symm
  have onto := hN n (hm.trans hn)
  exact ⟨⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mpr onto,onto⟩,e⟩

theorem pencil_vanish (h : ∀ n, FiniteDimensional ℂ (E n))
    (comm : ∀ n x, B (n+1) (A n x) = A (n+1) (B n x))
    (ha : ∃ N : ℕ, ∀ n, N ≤ n → Function.Surjective (A n))
    (hb : ∀ z : ℂ, ∃ N : ℕ, ∀ n, N ≤ n →
      Function.Surjective (B n - z • A n : E n →ₗ[ℂ] E (n+1))) :
    ∃ m : ℕ, ∀ n, m ≤ n → Subsingleton (E n) := by
  classical
  letI : ∀ n, FiniteDimensional ℂ (E n) := h
  obtain ⟨m,hm⟩ := pencil_stable_rank E A h ha
  refine ⟨m,fun n hn => ?_⟩
  by_contra hne
  letI : Nontrivial (E n) := not_subsingleton_iff_nontrivial.mp hne
  let e := LinearEquiv.ofBijective (A n) (hm n hn).1
  let T : Module.End ℂ (E n) := e.symm.toLinearMap.comp (B n)
  obtain ⟨z,hz⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  have ev : B n v = z • A n v := by
    have he : e.symm (B n v) = z • v := Module.End.mem_eigenspace_iff.mp hv.1
    change B n v = z • e v
    apply e.symm.injective
    rw [he, map_smul, LinearEquiv.symm_apply_apply]
  have propagate (k : ℕ) (hk : n ≤ k) :
      ∃ x : E k, x ≠ 0 ∧ B k x = z • A k x := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨v,hv.2,ev⟩
    | succ k hk ih =>
      obtain ⟨x,hx,he⟩ := ih
      refine ⟨A k x,fun h0 => hx ((hm k (hn.trans hk)).1.1
        (h0.trans (map_zero (A k)).symm)),?_⟩
      rw [comm, he, map_smul]
  obtain ⟨N,hN⟩ := hb z
  let k := max N n
  obtain ⟨x,hx,he⟩ := propagate k (le_max_right _ _)
  let l : E k →ₗ[ℂ] E (k+1) := B k - z • A k
  have hi : Function.Injective l :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hm k (by omega)).2).mpr
      (hN k (le_max_left _ _))
  apply hx
  apply hi
  rw [map_zero]
  exact sub_eq_zero.mpr he

end QHD.StacksBridge.Analytification
