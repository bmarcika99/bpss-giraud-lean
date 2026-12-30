import QHD.Log.PolynomialFields
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Etale.Weakly

/-! Recover the tangent line reading and its Euler quotients from fields.
Only the values on the image of the projection enter the transition law.
When this image is zero we explicitly extend by the monic node polynomial. -/

noncomputable section

namespace QHD.Log.PolynomialField
open Polynomial QHD.Algebra QHD.Geometry

variable {K N V T ι : Type*} [Field K] [AddCommGroup N] [Module K N]
    [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]
    {n : N →ₗ[K] V} {l e : ℤ}

private theorem extend_line [FiniteDimensional K T]
    (p : V →ₗ[K] T) (A : V →ₗ[K] Polynomial K)
    (hk : LinearMap.ker p = LinearMap.ker A) (hd : Module.finrank K T ≤ 1)
    (s : Finset ι) (a : ι → K) (hz : ∀ i ∈ s, ∀ x, (A x).eval (a i) = 0) :
    ∃ t : T →ₗ[K] Polynomial K, Function.Injective t ∧
      (∀ x, t (p x) = A x) ∧ ∀ i ∈ s, ∀ y, (t y).eval (a i) = 0 := by
  classical
  have zero (x : V) : p x = 0 ↔ A x = 0 := by
    change x ∈ LinearMap.ker p ↔ x ∈ LinearMap.ker A
    rw [hk]
  by_cases onto : Function.Surjective p
  · obtain ⟨g,hg⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    have h (y : T) : p (g y) = y := LinearMap.congr_fun hg y
    refine ⟨A.comp g,?_,?_,fun i hi y => hz i hi (g y)⟩
    · intro x y he
      change A (g x) = A (g y) at he
      have hh := (zero (g x - g y)).mpr (by rw [map_sub,he,sub_self])
      rwa [map_sub,h,h,sub_eq_zero] at hh
    · intro x
      change A (g (p x)) = A x
      rw [← sub_eq_zero,← map_sub,← zero,map_sub,h,sub_self]
  · have hp : ∀ x, p x = 0 := by
      intro x
      by_contra hx
      apply onto
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      have hlo := image_pos p ⟨x,hx⟩
      have hup := range_dim_le p
      omega
    have pos : 0 < Module.finrank K T := by
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      by_contra h
      apply onto
      intro y
      have hy : y = 0 := by
        by_contra hne
        exact h ⟨y,hne⟩
      exact ⟨0,(map_zero p).trans hy.symm⟩
    let u : T ≃ₗ[K] K := LinearEquiv.ofFinrankEq T K (by rw [Module.finrank_self]; omega)
    let P := nodePolynomial s a
    have hn : P ≠ 0 := (show P.Monic from monic_prod_X_sub_C a s).ne_zero
    let t : T →ₗ[K] Polynomial K := (u.toLinearMap.smulRight P)
    refine ⟨t,?_,?_,?_⟩
    · intro x y he
      have hh : u (x-y) • P = 0 := by
        change t (x-y) = 0
        rw [map_sub,he,sub_self]
      have hxy := (smul_eq_zero.mp hh).resolve_right hn
      rw [map_sub,sub_eq_zero] at hxy
      exact u.injective hxy
    · intro x
      rw [hp,map_zero,(zero x).mp (hp x)]
    · intro i hi y
      have he : P.eval (a i) = 0 := by
        unfold P nodePolynomial
        rw [eval_prod]
        exact Finset.prod_eq_zero hi (by simp)
      change (u y • P).eval (a i) = 0
      rw [eval_smul,he,smul_zero]

/-- Divide a family of polynomials by the same local parameter. -/
theorem euler_quotient (t : T →ₗ[K] Polynomial K) (a : K)
    (h : ∀ y, (t y).eval a = 0) :
    ∃ g : T →ₗ[K] Polynomial K, ∀ y, t y = (X - C a) * g y := by
  have ne : (X - C a : Polynomial K) ≠ 0 := (monic_X_sub_C a).ne_zero
  have hd (y : T) : ∃ q, t y = (X - C a) * q := dvd_iff_isRoot.mpr (h y)
  choose g hg using hd
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ },hg⟩
  · intro x y
    apply mul_left_cancel₀ ne
    rw [← hg,mul_add,← hg,← hg,map_add]
  · intro k x
    change g (k • x) = k • g x
    apply mul_left_cancel₀ ne
    rw [← hg,mul_smul_comm,← hg,map_smul]

theorem symbols [FiniteDimensional K N] [FiniteDimensional K T]
    (D : PolynomialField n l e) (p : V →ₗ[K] T) (hn : Function.Injective n)
    (hd : (Module.finrank K N : ℤ) = max 0 (l+1))
    (hex : LinearMap.range n = LinearMap.ker p) (ht : Module.finrank K T ≤ 1)
    (s : Finset ι) (a : ι → K) (hz : ∀ i ∈ s, ∀ x, (D.A x).eval (a i) = 0) :
    ∃ (t : T →ₗ[K] Polynomial K) (g : ι → T →ₗ[K] Polynomial K),
      Function.Injective t ∧ (∀ x, t (p x) = D.A x) ∧
      ∀ i ∈ s, ∀ y, t y = (X - C (a i)) * g i y := by
  classical
  obtain ⟨t,hi,he,hh⟩ := extend_line p D.A (hex.symm.trans (D.kernel hn hd)) ht s a hz
  have hh' (i : ι) : ∃ g : T →ₗ[K] Polynomial K,
      i ∈ s → ∀ y, t y = (X - C (a i)) * g y := by
    by_cases h : i ∈ s
    · obtain ⟨g,hg⟩ := euler_quotient t (a i) (hh i h)
      exact ⟨g,fun _ => hg⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose g hg using hh'
  exact ⟨t,g,hi,he,hg⟩

end QHD.Log.PolynomialField

#print axioms QHD.Log.PolynomialField.euler_quotient
#print axioms QHD.Log.PolynomialField.symbols
