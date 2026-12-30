import QHD.Log.ConormalTransition
import QHD.Geometry.ZeroBoundary
import QHD.StacksBridge.ZeroNormalization

/-! # Weight and tangential projection on a marked zero-residue branch -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Algebra QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
  {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}

def tangentWeight (M : Intersection ι) (z : RCycle ι) (i : ι) : ℤ :=
  2 - M.irow (beforeZeros M z) i

abbrev tangentProjection (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (t : ComponentSequences E O S L) {M : Intersection ι} {z : RCycle ι}
    (i : ZeroVertex M z) :=
  fieldMap ρ f 0 (branchSequence t i).tangent

end QHD.StacksBridge
