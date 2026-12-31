import QHD.StacksBridge.RelativeTangentDefectSupport

/-! # The global-to-chart bridge for the canonical tangent defect

The canonical cokernel is supported at the singular point.  Its global
sections can therefore be computed on any neighbourhood of that point.
This is the first step in identifying those sections with the local
lifting quotient; the remaining affine coordinate-ring identification
is deliberately kept explicit.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.Divisors
open QHD.StacksBridge.OpenCech
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.SurfaceFamily

variable {K J : Type u} [Field K] [Field J]
  {Y : SurfaceData K} {W : SurfaceData J} (D : SurfaceFamily Y W)

/-- Compute the global sections of the actual canonical tangent cokernel
on any open neighbourhood of its support point.  This is a linear
isomorphism over the original coefficient field, not just an additive
bijection of section sets. -/
def specialTangentDefect_sections_on_neighbourhood
    [IsLocallyNoetherian D.base] [IsClosedImmersion D.specialPoint]
    (hc : Stacks.Divisors.IsEffectiveCartierDivisor D.special.ker)
    (x : Y.scheme) (hx : IsClosed ({x} : Set Y.scheme))
    (charts : ProjectiveCotangentNeighbourhoods D.special D.morphism x)
    (U : Y.scheme.Opens) (hxU : x ∈ U) :
    surfaceH Y.base 0 D.specialTangentDefect ≃ₗ[K]
      OpenCech.fieldSections (RingHom.id K) Y.base D.specialTangentDefect U := by
  exact pointSupported_sections Y.base D.specialTangentDefect x hx
    (D.specialTangentDefect_supportedAt hc x charts) U hxU

/-- Finiteness of the local chart sections follows from finiteness of the
global defect sections.  The converse is also available because the
restriction map above is an isomorphism. -/
theorem finite_dimensional_specialTangentDefect_sections_on_neighbourhood
    [IsLocallyNoetherian D.base] [IsClosedImmersion D.specialPoint]
    (hc : Stacks.Divisors.IsEffectiveCartierDivisor D.special.ker)
    (x : Y.scheme) (hx : IsClosed ({x} : Set Y.scheme))
    (charts : ProjectiveCotangentNeighbourhoods D.special D.morphism x)
    (U : Y.scheme.Opens) (hxU : x ∈ U) :
    (FiniteDimensional K (surfaceH Y.base 0 D.specialTangentDefect) ↔
      FiniteDimensional K
        (OpenCech.fieldSections (RingHom.id K) Y.base D.specialTangentDefect U)) := by
  let e := specialTangentDefect_sections_on_neighbourhood D hc x hx charts U hxU
  constructor
  · intro h
    exact Module.Finite.equiv e
  · intro h
    exact Module.Finite.equiv e.symm

end QHD.StacksBridge.SurfaceFamily

#print axioms QHD.StacksBridge.SurfaceFamily.specialTangentDefect_sections_on_neighbourhood
#print axioms QHD.StacksBridge.SurfaceFamily.finite_dimensional_specialTangentDefect_sections_on_neighbourhood
