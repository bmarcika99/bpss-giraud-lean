import QHD.StacksBridge.GiraudNoether
import QHD.StacksBridge.KoszulSheaf

/-! # The symmetric cotangent powers in the BPSS surface comparison

The inputs left on the projective side are the comparison with the
homogeneous coordinate ring and the comparison with the diagonal layers.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.Ample
open QHD.Deformation.RationalHomology

universe u v

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  [IsProper p] [Smooth p] [IsIntegral X]

theorem cotangent_koszul (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    KoszulPowers p.relativeDifferentials (sym p.relativeDifferentials) := by
  letI := cotangent_rank p eqd hd
  exact koszulPowers p.relativeDifferentials

theorem cotangent_symmetric_rr (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (q : ℕ) (M : X.Modules) (hM : Line M) :
    6 * chi p (tensor (sym p.relativeDifferentials q) M) =
      symIndex (chi p M) (intersection p M (canonicalTwo p) + canonicalEulerDefect p)
        (canonicalSquare p) (hodgeEuler p) q :=
  symmetric_rr p eqd hd (cotangent_koszul p eqd hd) q M hM

variable {R : Type v} [CommRing R] [Algebra K R] (L : X.Modules) [IsInvertibleModule X L]
  (U : Submodule K R) [Module.Finite K U]

theorem noether_of_sections [CharZero K]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hL : Stacks.Ample.IsAmple X L)
    (hsections : ∃ N, ∀ n : ℕ, N ≤ n →
      Nonempty ((U ^ n : Submodule K R) ≃ₗ[K] sections p L (unit X) n))
    (hdiag : ∀ q : ℕ, ∃ N, ∀ i : ℕ, N ≤ i →
      Nonempty (diagonalPiece U i q ≃ₗ[K]
        sections p L (sym p.relativeDifferentials q) (2 * (i + 1 + q)))) :
    linearEuler p L + intersection p L (canonicalTwo p) = 0 ∧
      canonicalSquare p + hodgeEuler p = 12 * surfaceEuler p (structureModule X) +
        2 * canonicalEulerDefect p :=
  noether_of_diagonal p L U eqd hd hL (cotangent_koszul p eqd hd) hsections hdiag

theorem tangent_bpss_of_sections [CharZero K]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hL : Stacks.Ample.IsAmple X L)
    (hsections : ∃ N, ∀ n : ℕ, N ≤ n →
      Nonempty ((U ^ n : Submodule K R) ≃ₗ[K] sections p L (unit X) n))
    (hdiag : ∀ q : ℕ, ∃ N, ∀ i : ℕ, N ≤ i →
      Nonempty (diagonalPiece U i q ≃ₗ[K]
        sections p L (sym p.relativeDifferentials q) (2 * (i + 1 + q))))
    (canonical : canonicalEulerDefect p = 0)
    (V : TopCat.{0}) (comparison : hodgeEuler p = euler4 V) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V :=
  tangent_bpss_of_diagonal p L U eqd hd hL (cotangent_koszul p eqd hd)
    hsections hdiag canonical V comparison

end QHD.StacksBridge.Noether
