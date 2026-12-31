import QHD.Deformation.SingularPairs
import QHD.StacksBridge.SurfaceReplacement

/-! # The topological input for replacing the exceptional divisor

The common exterior must still identify the two relative homology
groups. The absolute maps, the exact sequences, both boundary
vanishings and finiteness of the relative groups are derived here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v

namespace QHD.StacksBridge
open QHD.Deformation.RationalHomology

structure SingularReplacement (ι : Type v) (F : TopCat.{0}) where
  exceptional : TopCat.{0}
  resolved : TopCat.{0}
  generic : TopCat.{0}
  inResolved : exceptional ⟶ resolved
  inGeneric : F ⟶ generic
  monoResolved : CategoryTheory.Mono inResolved
  monoGeneric : CategoryTheory.Mono inGeneric
  divisor : Exceptional ι exceptional
  finiteResolved : FiniteHomology resolved
  finiteGeneric : FiniteHomology generic
  exterior : ∀ n, relativeH inResolved n ≃ₗ[ℚ] relativeH inGeneric n

namespace SingularReplacement

variable {ι : Type v} {F : TopCat.{0}} (D : SingularReplacement ι F)

def replacement (hf : FiniteHomology F) (ht : IsZero (H F 4)) :
    SurfaceReplacement ι F := by
  letI := D.monoResolved
  letI := D.monoGeneric
  have hr := relative_finite D.inGeneric hf D.finiteGeneric
  exact {
    exceptional := D.exceptional
    resolved := D.resolved
    generic := D.generic
    relative := relativeH D.inGeneric
    inResolved := D.inResolved
    inGeneric := D.inGeneric
    divisor := D.divisor
    resolution := pairSequenceOfEquiv D.inResolved D.exterior D.finiteResolved hr D.divisor.four
    smoothing := pairSequenceOfEquiv D.inGeneric (fun n => LinearEquiv.refl ℚ _)
      D.finiteGeneric hr ht }

theorem difference [Fintype ι] (hf : FiniteHomology F) (ht : IsZero (H F 4)) :
    euler4 D.resolved - euler4 D.generic = (Fintype.card ι : ℤ) + 1 - euler4 F := by
  let C := D.replacement hf ht
  exact QHD.Deformation.RationalHomology.replacement C.divisor C.resolution C.smoothing

theorem disk_difference [Fintype ι] (disk : IsDisk F) :
    euler4 D.resolved - euler4 D.generic = (Fintype.card ι : ℤ) := by
  rw [D.difference disk.finite (disk.2 4 (by decide)),disk.euler]
  ring

end SingularReplacement
end QHD.StacksBridge

#print axioms QHD.StacksBridge.SingularReplacement.replacement
#print axioms QHD.StacksBridge.SingularReplacement.disk_difference
