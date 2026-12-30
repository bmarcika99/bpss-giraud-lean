import QHD.Geometry.ExactDimensions

/-! # Dimension of an exact tangent cohomology sequence -/

namespace QHD.Deformation
open QHD.Geometry

variable {K : Type*} [Field K]
variable {P S T N : Type*} [AddCommGroup P] [Module K P]
  [AddCommGroup S] [Module K S] [AddCommGroup T] [Module K T]
  [AddCommGroup N] [Module K N]

theorem tangent_dimension [FiniteDimensional K S] [FiniteDimensional K N]
    (δ : P →ₗ[K] S) (u : S →ₗ[K] T) (v : T →ₗ[K] N)
    (h : Subsingleton P) (hu : ExactAt δ u) (hv : ExactAt u v)
    (hs : Function.Surjective v) :
    Module.finrank K T = Module.finrank K S + Module.finrank K N := by
  letI : FiniteDimensional K T := finite_middle hv
  have hi : Function.Injective u := by
    apply LinearMap.ker_eq_bot.mp
    change LinearMap.range δ = LinearMap.ker u at hu
    rw [← hu]
    have hδ : δ = 0 := by
      apply LinearMap.ext
      intro x
      change δ x = 0
      rw [h.elim x 0, map_zero]
    rw [hδ, LinearMap.range_zero]
  have he := exactAt_rank_add hv
  rw [range_dim_of_injective u hi, range_dim_of_surjective v hs] at he
  exact he.symm

end QHD.Deformation
