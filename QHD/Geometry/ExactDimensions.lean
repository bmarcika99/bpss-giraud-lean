import QHD.Geometry.CohomologyExact
import Mathlib.RingTheory.Flat.TorsionFree

/-! Linear algebra over the coefficient field. The middle term of an
exact triple need not be known to be finite in advance. -/

namespace QHD.Geometry

open Module

variable {K : Type*} [Field K]
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem exact_at_of_function {f : U →ₗ[K] V} {g : V →ₗ[K] W} (h : Function.Exact f g) :
    ExactAt f g := (LinearMap.exact_iff.mp h).symm

theorem finite_middle [FiniteDimensional K U] [FiniteDimensional K W]
    {f : U →ₗ[K] V} {g : V →ₗ[K] W} (h : ExactAt f g) : FiniteDimensional K V := by
  let R := LinearMap.range f
  obtain ⟨T,ht⟩ := Submodule.exists_isCompl R
  let j : T →ₗ[K] W := g.comp T.subtype
  have hj : Function.Injective j := by
    intro x y he
    have hm : (x : V) - (y : V) ∈ R := by
      change (x : V) - (y : V) ∈ LinearMap.range f
      unfold ExactAt at h
      rw [h, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr he
    have hh : (x : V) - (y : V) ∈ R ⊓ T := ⟨hm, T.sub_mem x.property y.property⟩
    rw [ht.disjoint.eq_bot] at hh
    exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot K).mp hh))
  letI : FiniteDimensional K T := FiniteDimensional.of_injective j hj
  letI : FiniteDimensional K R := inferInstanceAs (Module.Finite K (LinearMap.range f))
  exact Module.Finite.equiv (R.prodEquivOfIsCompl T ht)

theorem exact_dim_le [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    {f : U →ₗ[K] V} {g : V →ₗ[K] W} (h : ExactAt f g) :
    finrank K V ≤ finrank K U + finrank K W := by
  have a := exactAt_rank_add h
  have b := LinearMap.finrank_range_add_finrank_ker f
  have c := range_dim_le g
  omega

theorem image_le_of_injective [FiniteDimensional K V] (f : U →ₗ[K] V)
    (hf : Function.Injective f) [FiniteDimensional K U] : finrank K U ≤ finrank K V := by
  rw [← range_dim_of_injective f hf]
  exact range_dim_le f

theorem image_pos [FiniteDimensional K V] (f : U →ₗ[K] V)
    (hf : ∃ u, f u ≠ 0) : 1 ≤ (finrank K (LinearMap.range f) : ℤ) := by
  obtain ⟨u,hu⟩ := hf
  have h : 0 < finrank K (LinearMap.range f) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨f u, LinearMap.mem_range.mpr ⟨u,rfl⟩⟩, fun he => hu (congrArg Subtype.val he)⟩
  omega

theorem image_zero (f : U →ₗ[K] V) (hf : ∀ u, f u = 0) :
    (finrank K (LinearMap.range f) : ℤ) = 0 := by
  have he : f = 0 := LinearMap.ext hf
  rw [he, LinearMap.range_zero, finrank_bot, Int.ofNat_zero]

end QHD.Geometry

#print axioms QHD.Geometry.finite_middle
#print axioms QHD.Geometry.exact_dim_le
