import QHD.StacksBridge.NoetherSegre
import QHD.StacksBridge.NoetherTwists

/-! # Noether's formula from the projective diagonal

For a projective embedding, take U to be the degree-one generators in
its homogeneous coordinate ring. The degree n space of the Segre ring
is the tensor square of U^n. On the product the antisymmetric sections
generate the ideal sheaf of the diagonal. The qth quotient of the
resulting filtration of the Segre ring in degree n = i + 1 + q is
compared with the sections of Sym^q Ω¹ twisted by L^(2n).

The projective comparisons and the construction of the symmetric
power sequences are explicit inputs below. The uniform Hilbert
bound, swap trace, Serre vanishing and the Euler polynomials are
proved independently. The topological Euler comparison enters only
in the last theorem.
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

variable {K : Type u} [Field K] {R : Type v} [CommRing R] [Algebra K R]

abbrev piece {A : Type*} [CommRing A] [Algebra K A] (C D : Submodule K A) :=
  C ⧸ D.comap C.subtype

theorem piece_dimension {A : Type*} [CommRing A] [Algebra K A]
    {C D : Submodule K A} [Module.Finite K C] (h : D ≤ C) :
    (Module.finrank K (piece C D) : ℤ) =
      (Module.finrank K C : ℤ) - Module.finrank K D := by
  have t := (D.comap C.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at t
  unfold piece
  omega

abbrev diagonalPiece (U : Submodule K R) (i q : ℕ) :=
  piece (segre U ^ (i + 1) * minors U ^ q) (segre U ^ i * minors U ^ (q + 1))

theorem diagonal_dimension (U : Submodule K R) [Module.Finite K U] (i q : ℕ) :
    layer (dim (segre U) (minors U)) i q =
      (Module.finrank K (diagonalPiece U i q) : ℤ) := by
  letI := segre_finite U
  letI : Module.Finite K (minors U) := by unfold minors skew; infer_instance
  have hC : Module.Finite K ↥(segre U ^ (i + 1) * minors U ^ q) :=
    finite_block (segre U) (minors U) (i + 1) q
  have hle : segre U ^ i * minors U ^ (q + 1) ≤
      segre U ^ (i + 1) * minors U ^ q :=
    next_le (skew_le (flip_stable U)) i q
  exact (@piece_dimension K _ _ _ _
    (segre U ^ (i + 1) * minors U ^ q)
    (segre U ^ i * minors U ^ (q + 1)) hC hle).symm

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [IsProper p] [Smooth p] [IsIntegral X]
  (L : X.Modules) [IsInvertibleModule X L] (U : Submodule K R) [Module.Finite K U]
  {S : ℕ → X.Modules}

/-- The two section comparisons are stated before passing to Euler
characteristics. For each q the threshold for the diagonal piece may
depend on q. -/
theorem noether_of_diagonal [CharZero K]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hL : Stacks.Ample.IsAmple X L)
    (hs : KoszulPowers p.relativeDifferentials S)
    (hsections : ∃ N, ∀ n : ℕ, N ≤ n →
      Nonempty ((U ^ n : Submodule K R) ≃ₗ[K] sections p L (unit X) n))
    (hdiag : ∀ q : ℕ, ∃ N, ∀ i : ℕ, N ≤ i →
      Nonempty (diagonalPiece U i q ≃ₗ[K] sections p L (S q) (2 * (i + 1 + q)))) :
    linearEuler p L + intersection p L (canonicalTwo p) = 0 ∧
      canonicalSquare p + hodgeEuler p = 12 * surfaceEuler p (structureModule X) +
        2 * canonicalEulerDefect p := by
  letI := segre_finite U
  letI : Module.Finite K (minors U) := by unfold minors skew; infer_instance
  refine noether_of_layers_general (l := intersection p L L) (b := intersection p L (canonicalTwo p))
    (c := linearEuler p L + intersection p L (canonicalTwo p)) (d := canonicalEulerDefect p)
    (dim_bound (segre U) (minors U)) ?_ ?_
  · obtain ⟨N, hN⟩ := hsections
    obtain ⟨P, hP⟩ := eventual_sections p L hL (unit X) (unit_coherent p)
    refine ⟨max N P, fun n hn => ?_⟩
    obtain ⟨e⟩ := hN n (by omega)
    rw [alt_segre, e.finrank_eq, hP n (by omega)]
    unfold twist
    rw [chi_unit_tensor p (line_coherent p (power_line L n))]
    rw [line_polynomial p L eqd hd n]
    ring
  · intro q
    letI := hs.1 q
    obtain ⟨N, hN⟩ := hdiag q
    obtain ⟨P, hP⟩ := eventual_sections p L hL (S q) (coherent p (S q) (q + 1))
    refine ⟨max N P, fun i hi => ?_⟩
    obtain ⟨e⟩ := hN i (by omega)
    rw [diagonal_dimension, e.finrank_eq, hP (2 * (i + 1 + q)) (by omega),
      layer_polynomial p L eqd hd hs (i + 1 + q) q, Nat.cast_add, Nat.cast_add, Nat.cast_one]

/-- The surface identity used in the compact BPSS comparison, with
Noether's equality eliminated in favour of projective data. -/
theorem tangent_bpss_of_diagonal [CharZero K]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hL : Stacks.Ample.IsAmple X L)
    (hs : KoszulPowers p.relativeDifferentials S)
    (hsections : ∃ N, ∀ n : ℕ, N ≤ n →
      Nonempty ((U ^ n : Submodule K R) ≃ₗ[K] sections p L (unit X) n))
    (hdiag : ∀ q : ℕ, ∃ N, ∀ i : ℕ, N ≤ i →
      Nonempty (diagonalPiece U i q ≃ₗ[K] sections p L (S q) (2 * (i + 1 + q))))
    (canonical : canonicalEulerDefect p = 0)
    (V : TopCat.{0}) (comparison : hodgeEuler p = euler4 V) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V := by
  have hn := (noether_of_diagonal p L U eqd hd hL hs hsections hdiag).2
  rw [canonical, mul_zero, add_zero] at hn
  exact tangent_bpss_of_noether p eqd hd V canonical hn comparison

end QHD.StacksBridge.Noether
