import QHD.StacksBridge.SingularFunctionals
import QHD.StacksBridge.FourDegreeEuler
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! # Singular cochains with comparison-field coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open QHD.Deformation.RationalHomology

variable (L : Type u) [Field L] [CharZero L]

def precomposeQ {M N : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (e : M ≃ₗ[ℚ] N) :
    (N →ₗ[ℚ] L) ≃ₗ[L] (M →ₗ[ℚ] L) where
  toFun t := t.comp e.toLinearMap
  invFun t := t.comp e.symm.toLinearMap
  left_inv t := by ext x; simp
  right_inv t := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluationEquiv (S : ShortComplex (ModuleCat.{0} ℚ)) :
    (dualRow L S).homology ≃ₗ[L] (S.homology →ₗ[ℚ] L) :=
  (dualRow L S).moduleCatHomologyIso.toLinearEquiv.trans
    ((Submodule.quotEquivOfEq _ _ (evaluate_kernel L S)).trans
      (((evaluate L S).quotKerEquivOfSurjective (evaluate_surjective L S)).trans
        (precomposeQ L S.moduleCatHomologyIso.toLinearEquiv)))

variable (V : TopCat.{0})

/-- Extend the project's rational singular complex by zero in negative
degrees. The opposite embedding preserves chain (downward) indexing. -/
abbrev chains : ChainComplex (ModuleCat.{0} ℚ) ℤ :=
  (singularQ.obj V).extend ComplexShape.embeddingUpNat.op

def cochains : CochainComplex (ModuleCat.{u} L) ℤ where
  X i := values L ((chains V).X i)
  d i j := transposeQ L ((chains V).d j i)
  shape i j h := by
    rw [(chains V).shape j i h, transpose_zero]
  d_comp_d' i j k _ _ := by
    rw [transpose_comp, HomologicalComplex.d_comp_d, transpose_zero]

/-- Universal coefficients over ℚ, including degree zero. Reversing
the complex shape interchanges the previous and next indices. -/
def singularEquiv (n : ℕ) :
    (cochains L V).homology (n : ℤ) ≃ₗ[L] (H V n →ₗ[ℚ] L) := by
  let e : (chains V).homology (n : ℤ) ≅ H V n :=
    (singularQ.obj V).extendHomologyIso ComplexShape.embeddingUpNat.op
      (show ComplexShape.embeddingUpNat.op.f n = (n : ℤ) from rfl)
  exact (evaluationEquiv L ((chains V).sc (n : ℤ))).trans
    (precomposeQ L e.symm.toLinearEquiv)

/-- A finite-dimensional space of L-valued functionals detects
finite-dimensionality of the underlying rational vector space. -/
theorem finite_of_functionals (M : Type) [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional L (M →ₗ[ℚ] L)] : FiniteDimensional ℚ M := by
  classical
  obtain ⟨s, ⟨b⟩⟩ := Module.Basis.exists_basis ℚ M
  let e : (s → L) ≃ₗ[L] (M →ₗ[ℚ] L) := b.constr L
  letI : FiniteDimensional L (s → L) := Module.Finite.equiv e.symm
  letI : Finite s := Module.Finite.finite_basis
    (Module.Basis.span (Pi.linearIndependent_single_one s L))
  exact Module.Finite.of_basis b

theorem singular_rank (n : ℕ) (h : FiniteDimensional L ((cochains L V).homology (n : ℤ))) :
    FiniteDimensional ℚ (H V n) ∧
    (Module.finrank L ((cochains L V).homology (n : ℤ)) : ℤ) = betti V n := by
  letI := h
  letI := Module.Finite.equiv (singularEquiv L V n)
  letI := finite_of_functionals L (H V n)
  let e : (Fin (Module.finrank ℚ (H V n)) → L) ≃ₗ[L] (H V n →ₗ[ℚ] L) :=
    (Module.finBasis ℚ (H V n)).constr L
  refine ⟨inferInstance, congrArg Int.ofNat ?_⟩
  rw [((singularEquiv L V n).trans e.symm).finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem euler_of_ranks {K : Type u} [Field K] (A : ℤ → ModuleCat.{u} K)
    (rank : ∀ n : ℕ, n ≤ 4 → dimAt A (n : ℤ) = betti V n) :
    euler A = euler4 V := by
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·)
      (congrArg₂ (· + ·)
        (congrArg₂ (· - ·) (rank 0 (by decide)) (rank 1 (by decide)))
        (rank 2 (by decide)))
      (rank 3 (by decide)))
    (rank 4 (by decide))

end QHD.StacksBridge.HodgeComparison
