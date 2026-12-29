import QHD.Lattice.MatrixBridge
import QHD.Geometry.ExactDimensions

/-! The global numerical part of Wahl's calculation. The surface
Riemann–Roch formulas, the Leray and special-fibre comparisons and
the local Euler jump are geometric premises. Keeping the Milnor fibre
Euler number free exhibits the correction term before specializing to
a rational homology disk. -/

namespace QHD.Deformation
open QHD.Numerical QHD.Geometry

structure GlobalComparison (vertices : ℕ) (hT beta : ℤ) where
  tangentGeneric : ℤ
  tangentRelativeSpecial : ℤ
  tangentSpecial : ℤ
  tangentResolved : ℤ
  structureGeneric : ℤ
  structureResolved : ℤ
  c2Generic : ℤ
  c2Resolved : ℤ
  exceptionalEuler : ℤ
  fibreEuler : ℤ
  flatTangent : tangentRelativeSpecial = tangentGeneric
  lifting : tangentSpecial = tangentRelativeSpecial + beta
  leray : tangentResolved = tangentSpecial - hT
  flatStructure : structureGeneric = structureResolved
  rrGeneric : tangentGeneric = 14 * structureGeneric - 2 * c2Generic
  rrResolved : tangentResolved = 14 * structureResolved - 2 * c2Resolved
  tree : exceptionalEuler = (vertices : ℤ) + 1
  specialization : c2Resolved - c2Generic = exceptionalEuler - fibreEuler

theorem GlobalComparison.defect_eq {vertices : ℕ} {hT beta : ℤ}
    (c : GlobalComparison vertices hT beta) :
    beta = hT - 2 * vertices + 2 * (c.fibreEuler - 1) := by
  have a := c.flatTangent
  have b := c.lifting
  have d := c.leray
  have e := c.flatStructure
  have f := c.rrGeneric
  have g := c.rrResolved
  have h := c.tree
  have j := c.specialization
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem normal_sum (M : Intersection ι) :
    (∑ i, (-M.entry i i - 1)) = M.matrixFramingSum + 2 * (Fintype.card ι : ℤ) := by
  calc
    _ = ∑ i, ((-M.entry i i - 3) + 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Intersection.matrixFramingSum, nsmul_eq_mul] <;> ring

theorem wahl_formula (M : Intersection ι) {hS hT beta : ℤ}
    (n : hT = hS + ∑ i, (-M.entry i i - 1))
    (c : GlobalComparison (Fintype.card ι) hT beta) :
    beta = hS + M.matrixFramingSum + 2 * (c.fibreEuler - 1) := by
  rw [normal_sum] at n
  have h := c.defect_eq
  omega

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

#print axioms QHD.Deformation.GlobalComparison.defect_eq
#print axioms QHD.Deformation.normal_sum
#print axioms QHD.Deformation.wahl_formula
#print axioms QHD.Deformation.tangent_dimension
