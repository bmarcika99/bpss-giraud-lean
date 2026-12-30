import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-! Dimension identities for the exact sequences of cohomology of
exceptional cycles. The input is actual linear maps and exactness of their
ranges and kernels. This does not yet construct sheaf cohomology or prove
that a specific geometric restriction sequence gives these maps. -/

namespace QHD.Geometry
open Module

variable {K : Type*} [Field K]

/-- Exactness at the middle vector space. -/
def ExactAt {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) : Prop := LinearMap.range f = LinearMap.ker g

section Dimensions
variable {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- Exactness at B gives rank f + rank g = dim B. No finite-dimensionality
of A or C is needed for this identity. -/
theorem exactAt_rank_add [FiniteDimensional K B]
    {f : A →ₗ[K] B} {g : B →ₗ[K] C} (h : ExactAt f g) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.range g) = finrank K B := by
  have hr := LinearMap.finrank_range_add_finrank_ker g
  change LinearMap.range f = LinearMap.ker g at h
  rw [← h] at hr
  omega

theorem range_dim_of_injective [FiniteDimensional K A] (f : A →ₗ[K] B)
    (h : Function.Injective f) : finrank K (LinearMap.range f) = finrank K A := by
  have hr := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.ker_eq_bot.mpr h, finrank_bot, add_zero] at hr
  exact hr

theorem range_dim_of_surjective (f : A →ₗ[K] B) (h : Function.Surjective f) :
    finrank K (LinearMap.range f) = finrank K B := by
  rw [LinearMap.range_eq_top.mpr h, finrank_top]

theorem range_dim_le [FiniteDimensional K B] (f : A →ₗ[K] B) :
    finrank K (LinearMap.range f) ≤ finrank K B := by
  have h : LinearMap.range f ≤ (⊤ : Submodule K B) := le_top
  simpa only [finrank_top] using Submodule.finrank_mono h

end Dimensions

section Restriction
variable {U A B C Q : Type*}
variable [AddCommGroup U] [Module K U] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
  [AddCommGroup Q] [Module K Q]
  [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C]
  [FiniteDimensional K Q]

/-- The restriction long exact sequence
H^0(F) -> H^0(F|D) -> H^1(F(-D)) -> H^1(F) -> H^1(F|D) -> 0.
U = H^0(F) may be infinite-dimensional. All other terms are finite.
The resulting identity is used for each computation-sequence step. -/
theorem restriction_h1_difference (r : U →ₗ[K] Q) (δ : Q →ₗ[K] A)
    (i : A →ₗ[K] B) (p : B →ₗ[K] C)
    (h₀ : ExactAt r δ) (h₁ : ExactAt δ i) (h₂ : ExactAt i p)
    (hs : Function.Surjective p) :
    (finrank K A : ℤ) - finrank K B =
      (finrank K Q : ℤ) - finrank K (LinearMap.range r) - finrank K C := by
  have hq := exactAt_rank_add h₀
  have ha := exactAt_rank_add h₁
  have hb := exactAt_rank_add h₂
  rw [range_dim_of_surjective p hs] at hb
  omega

end Restriction

section FiniteRestriction
variable {A₀ B₀ C₀ A₁ B₁ C₁ : Type*}
variable [AddCommGroup A₀] [Module K A₀] [FiniteDimensional K A₀]
  [AddCommGroup B₀] [Module K B₀] [FiniteDimensional K B₀]
  [AddCommGroup C₀] [Module K C₀] [FiniteDimensional K C₀]
  [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
  [AddCommGroup B₁] [Module K B₁] [FiniteDimensional K B₁]
  [AddCommGroup C₁] [Module K C₁] [FiniteDimensional K C₁]

/-- Euler characteristic and upper bounds in the six-term exact sequence
0 -> A0 -> B0 -> C0 -> A1 -> B1 -> C1 -> 0.
For finite cycles, these are precisely the conclusions of the long exact
sequence needed for the line-bundle induction. -/
theorem finite_restriction_dimensions
    (a : A₀ →ₗ[K] B₀) (b : B₀ →ₗ[K] C₀) (δ : C₀ →ₗ[K] A₁)
    (c : A₁ →ₗ[K] B₁) (d : B₁ →ₗ[K] C₁)
    (ha : Function.Injective a) (hab : ExactAt a b) (hbδ : ExactAt b δ)
    (hδc : ExactAt δ c) (hcd : ExactAt c d) (hd : Function.Surjective d) :
    ((finrank K B₀ : ℤ) - finrank K B₁ =
      ((finrank K A₀ : ℤ) - finrank K A₁) +
      ((finrank K C₀ : ℤ) - finrank K C₁)) ∧
    finrank K B₀ ≤ finrank K A₀ + finrank K C₀ ∧
    finrank K B₁ ≤ finrank K A₁ + finrank K C₁ := by
  have h0 := exactAt_rank_add hab
  have h1 := exactAt_rank_add hbδ
  have h2 := exactAt_rank_add hδc
  have h3 := exactAt_rank_add hcd
  rw [range_dim_of_injective a ha] at h0
  rw [range_dim_of_surjective d hd] at h3
  refine ⟨?_, ?_, ?_⟩ <;> omega

end FiniteRestriction

section NonzeroResidue
variable {A B X Y : Type*}
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [FiniteDimensional K X] [FiniteDimensional K Y]

/-- In a commuting square with an isomorphism on the restricted H^0
spaces, the cokernel dimension for the upper restriction map is at least
that for the lower restriction map. This is the nonzero-residue step. -/
theorem cokernel_comparison_of_square (rS : A →ₗ[K] X) (rO : B →ₗ[K] Y)
    (u : A →ₗ[K] B) (v : X ≃ₗ[K] Y)
    (comm : ∀ a, v (rS a) = rO (u a)) :
    (finrank K Y : ℤ) - finrank K (LinearMap.range rO) ≤
      (finrank K X : ℤ) - finrank K (LinearMap.range rS) := by
  have hin : ∀ x : LinearMap.range rS, v x.1 ∈ LinearMap.range rO := by
    intro x
    obtain ⟨a,ha⟩ := LinearMap.mem_range.mp x.2
    exact LinearMap.mem_range.mpr ⟨u a, by rw [← comm, ha]⟩
  let f : LinearMap.range rS →ₗ[K] LinearMap.range rO :=
    { toFun := fun x => ⟨v x.1, hin x⟩
      map_add' := by intro x y; apply Subtype.ext; exact map_add v _ _
      map_smul' := by intro a x; apply Subtype.ext; exact map_smul v _ _ }
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply v.injective
    exact congrArg Subtype.val he
  have hi := range_dim_of_injective f hf
  have hb := range_dim_le f
  have hd := v.finrank_eq
  omega

end NonzeroResidue
end QHD.Geometry

#print axioms QHD.Geometry.restriction_h1_difference
#print axioms QHD.Geometry.finite_restriction_dimensions
#print axioms QHD.Geometry.cokernel_comparison_of_square
