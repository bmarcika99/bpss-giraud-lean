import QHD.Deformation.RationalHomology
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Limits.Shapes.Countable

/-! # Exact sequences of the actual singular pairs

Take the cokernel of the map of rational singular chain complexes.
The connecting morphisms and all three exactness statements come
from the homology sequence in mathlib. In degree zero epimorphy
comes from the shape of the complex. In degree four the boundary
lands in a zero group, so no truncation of the relative complex is
needed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace QHD.Deformation.RationalHomology
open QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

abbrev singularQ : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

variable {X Y : TopCat.{0}} (j : X ⟶ Y)

abbrev relativeChains := cokernel (singularQ.map j)

abbrev relativeH (n : ℕ) : ModuleCat.{0} ℚ := (relativeChains j).homology n

abbrev chainSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ) :=
  ShortComplex.mk (singularQ.map j) (cokernel.π (singularQ.map j)) (cokernel.condition _)

abbrev toRelative (n : ℕ) : H Y n →ₗ[ℚ] relativeH j n :=
  (HomologicalComplex.homologyMap (cokernel.π (singularQ.map j)) n).hom

theorem toRelative_zero : Function.Surjective (toRelative j 0) := by
  apply (ModuleCat.epi_iff_surjective
    (HomologicalComplex.homologyMap (cokernel.π (singularQ.map j)) 0)).mp
  exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ _ (by simp)

variable [Mono j]

theorem chainSequence_exact : (chainSequence j).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (singularQ.map j))
    (inferInstanceAs (Mono (singularQ.map j))) (inferInstanceAs (Epi (cokernel.π (singularQ.map j))))

abbrev relativeBoundary (n : ℕ) : relativeH j (n+1) →ₗ[ℚ] H X n :=
  ((chainSequence_exact j).δ (n+1) n rfl).hom

theorem exact_at_piece (n : ℕ) :
    Function.Exact (relativeBoundary j n) ((chainsH n).map j).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((chainSequence_exact j).homology_exact₁ (n+1) n rfl)

theorem exact_at_space (n : ℕ) :
    Function.Exact ((chainsH n).map j).hom (toRelative j n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((chainSequence_exact j).homology_exact₂ n)

theorem exact_at_relative (n : ℕ) :
    Function.Exact (toRelative j (n+1)) (relativeBoundary j n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((chainSequence_exact j).homology_exact₃ (n+1) n rfl)

def FiniteHomology (X : TopCat.{0}) : Prop :=
  ∀ n, FiniteDimensional ℚ (H X n)

theorem IsDisk.finite {F : TopCat.{0}} (disk : IsDisk F) : FiniteHomology F := by
  intro n
  cases n with
  | zero =>
    letI := disk.1
    letI : FiniteDimensional ℚ (ModuleCat.of ℚ ℚ) := inferInstanceAs (FiniteDimensional ℚ ℚ)
    let e : H F 0 ≅ ModuleCat.of ℚ ℚ := asIso (F.singularHomology₀ε (ModuleCat.of ℚ ℚ))
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective
  | succ n =>
    letI : Subsingleton (H F (n+1)) :=
      ModuleCat.subsingleton_of_isZero (disk.2 _ (Nat.succ_pos n))
    letI : Finite (H F (n+1)) := Finite.of_subsingleton
    infer_instance

theorem relative_finite (hx : FiniteHomology X) (hy : FiniteHomology Y) :
    ∀ n, FiniteDimensional ℚ (relativeH j n) := by
  intro n
  cases n with
  | zero =>
    letI := hy 0
    exact FiniteDimensional.of_surjective (toRelative j 0) (toRelative_zero j)
  | succ n =>
    letI := hy (n+1)
    letI := hx n
    exact finite_middle (exact_at_of_function (exact_at_relative j n))

theorem piece_finite (hy : FiniteHomology Y)
    (hr : ∀ n, FiniteDimensional ℚ (relativeH j n)) : FiniteHomology X := by
  intro n
  letI := hy n
  letI := hr (n+1)
  exact finite_middle (exact_at_of_function (exact_at_piece j n))

/-- Transport along an identification of relative groups. The maps of
absolute homology remain the maps induced by the original inclusion. -/
def pairSequenceOfEquiv {V : ℕ → ModuleCat.{0} ℚ}
    (e : ∀ n, relativeH j n ≃ₗ[ℚ] V n) (hy : FiniteHomology Y)
    (hv : ∀ n, FiniteDimensional ℚ (V n)) (ht : IsZero (H X 4)) :
    PairSequence j V where
  proj n := (e n).toLinearMap.comp (toRelative j n)
  delta n := (relativeBoundary j n).comp (e (n+1)).symm.toLinearMap
  atPiece n := by
    apply exact_at_of_function
    intro x
    rw [exact_at_piece j n x]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨e (n+1) y, by simp⟩
    · rintro ⟨y,rfl⟩
      exact ⟨(e (n+1)).symm y,rfl⟩
  atSpace n := by
    apply exact_at_of_function
    exact (exact_at_space j n).comp_injective (e n) (e n).injective (map_zero (e n))
  atRelative n := by
    apply exact_at_of_function
    exact (LinearEquiv.conj_exact_iff_exact (toRelative j (n+1)) (relativeBoundary j n)
      (e (n+1))).mpr (exact_at_relative j n)
  bottom := (e 0).surjective.comp (toRelative_zero j)
  top := by
    ext x
    exact (ModuleCat.subsingleton_of_isZero ht).elim _ _
  finitePiece := piece_finite j hy (fun n => by
    letI := hv n
    exact FiniteDimensional.of_injective (e n).toLinearMap (e n).injective)
  finiteSpace := hy
  finiteRelative := hv

end QHD.Deformation.RationalHomology

#print axioms QHD.Deformation.RationalHomology.toRelative_zero
#print axioms QHD.Deformation.RationalHomology.exact_at_piece
#print axioms QHD.Deformation.RationalHomology.exact_at_space
#print axioms QHD.Deformation.RationalHomology.exact_at_relative
#print axioms QHD.Deformation.RationalHomology.pairSequenceOfEquiv
