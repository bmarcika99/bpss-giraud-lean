import QHD.StacksBridge.AnalyticHodgeEuler
import QHD.StacksBridge.BettiRealization

/-! # The Hodge and topological Euler characteristics

The analytic comparison is split into termwise coherent comparison,
a local Poincaré lemma, and the singular resolution over a common
coefficient sheaf. The comparison field may differ from the field over
which the algebraic surface was defined.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom
open SurfaceRR
open scoped TensorProduct

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  {L : Type} [Field L] [Algebra K L] {V : TopCat.{0}}
  (O : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0})
  (ρ : L →+* SectionRing (ringSheaf O) ⊤)

open QHD.Deformation.RationalHomology

/-- An augmented three-term complex on the given space, intended to be
the holomorphic de Rham complex. -/
def HolomorphicResolution : Prop :=
  ∃ (A : Resolution O) (α : coefficients O ⟶ A),
    A.obj.IsStrictlyGE 0 ∧ (∀ i : ℤ, 2 < i → IsZero (A.obj.X i)) ∧
    FormsComparison p O ρ A ∧ LocallyIso O α

variable [CharZero L]

/-- A common realization for the two local resolutions. The space V
is an input, as in the two pairs in SingularReplacement. -/
def Realized (p : X ⟶ Spec (.of K)) (V : TopCat.{0})
    (L : Type) [Field L] [CharZero L] [Algebra K L] : Prop :=
  ∃ (R : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0})
    (σ : L →+* SectionRing (ringSheaf R) ⊤),
    HolomorphicResolution p R σ ∧ SingularResolution R σ

variable [IsProper p] [Smooth p]

theorem hodge_topological (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (h : Realized p V L) :
    hodgeEuler p = euler4 V ∧ FiniteHomology V ∧ (∀ n : ℕ, 4 < n → Subsingleton (H V n)) := by
  obtain ⟨R, σ, ⟨A, α, lo, hi, gaga, poincare⟩, hs⟩ := h
  letI := lo
  obtain ⟨hb, he⟩ := analytic_euler p R σ eqd hd A hi gaga
  obtain ⟨fin, vanish, cmp⟩ := betti_euler R σ hs A α poincare hb
  exact ⟨he.trans cmp, fin, vanish⟩

end QHD.StacksBridge.HodgeComparison
