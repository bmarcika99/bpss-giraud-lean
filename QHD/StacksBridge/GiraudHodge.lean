import QHD.StacksBridge.GiraudProjective
import QHD.StacksBridge.HodgeTopological
import QHD.StacksBridge.SingularReplacement

/-! # The surface inputs to the BPSS Giraud comparison

Apply the same theorem independently to the resolved surface and to
the smooth fibre. They need not be defined over the same field.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open AlgebraicGeometry TopologicalSpace SurfaceRR
open QHD.Deformation.RationalHomology

universe v w

variable {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of K)) [Smooth p]
  {L : Type} [Field L] [CharZero L] [Algebra K L] {V : TopCat.{0}}

/-- The BPSS formula with the numerical comparison removed. -/
theorem tangent_bpss_of_realization (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (h : Realized p V L) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p proj
  exact Noether.tangent_bpss_of_projective p proj eqd hd V (hodge_topological p eqd hd h).1

variable {J : Type v} [Field J] [CharZero J] {Y : Scheme.{v}} [IsIntegral Y]
  (q : Y ⟶ Spec (.of J)) [Smooth q]
  {E : Type} [Field E] [CharZero E] [Algebra J E] {W : TopCat.{0}}

/-- Starting with the two inclusions and the common exterior, construct
the replacement and the two tangent formulas used in GiraudCompactWahl.
Finiteness on the compact spaces follows from the same calculation. -/
theorem compact_comparisons (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (hp : Realized p V L)
    (proj' : IsProjectiveMorphism q) (eqd' : TopologicalSpace.Equidimensional Y)
    (hd' : topologicalKrullDim Y = ((2 : ℕ) : WithBot ℕ∞)) (hq : Realized q W E)
    {ι : Type w} {D F : TopCat.{0}} (j : D ⟶ V) (k : F ⟶ W) [CategoryTheory.Mono j] [CategoryTheory.Mono k]
    (divisor : Exceptional ι D) (exterior : ∀ n, relativeH j n ≃ₗ[ℚ] relativeH k n) :
    ∃ spaces : SingularReplacement ι F, spaces.resolved = V ∧ spaces.generic = W ∧
      surfaceEuler q (tangentSheaf q) =
        14 * surfaceEuler q (structureModule Y) - 2 * euler4 spaces.generic ∧
      surfaceEuler p (tangentSheaf p) =
        14 * surfaceEuler p (structureModule X) - 2 * euler4 spaces.resolved := by
  letI : IsProper p := isProper_of_isProjectiveMorphism p proj
  letI : IsProper q := isProper_of_isProjectiveMorphism q proj'
  let spaces : SingularReplacement ι F := {
    exceptional := D
    resolved := V
    generic := W
    inResolved := j
    inGeneric := k
    monoResolved := inferInstance
    monoGeneric := inferInstance
    divisor := divisor
    finiteResolved := (hodge_topological p eqd hd hp).2.1
    finiteGeneric := (hodge_topological q eqd' hd' hq).2.1
    exterior := exterior }
  exact ⟨spaces, rfl, rfl, tangent_bpss_of_realization q proj' eqd' hd' hq,
    tangent_bpss_of_realization p proj eqd hd hp⟩

end QHD.StacksBridge.HodgeComparison
