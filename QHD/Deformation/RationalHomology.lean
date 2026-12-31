import QHD.Geometry.ExactDimensions
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-! # Euler characteristics of the two topological pairs

Use rational singular homology and the actual map induced by the
inclusion of the local piece. The maps to and from relative groups,
exactness and the common exterior identification are geometric inputs.
The alternating sum calculation is internal. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace QHD.Deformation
open QHD.Geometry

namespace RationalHomology

abbrev chainsH (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

abbrev H (X : TopCat.{0}) (n : ℕ) := (chainsH n).obj X

def betti (X : TopCat.{0}) (n : ℕ) : ℤ := Module.finrank ℚ (H X n)

def alt (a : ℕ → ℤ) := a 0 - a 1 + a 2 - a 3 + a 4

/-- The degrees relevant to a compact real four-dimensional fibre. -/
def euler4 (X : TopCat.{0}) := alt (betti X)

theorem betti_zero (X : TopCat.{0}) [PathConnectedSpace X] : betti X 0 = 1 := by
  let e : H X 0 ≅ ModuleCat.of ℚ ℚ := asIso (X.singularHomology₀ε (ModuleCat.of ℚ ℚ))
  unfold betti
  rw [e.toLinearEquiv.finrank_eq]
  change (Module.finrank ℚ ℚ : ℤ) = 1
  rw [CommSemiring.finrank_self] <;> rfl

theorem betti_vanish {X : TopCat.{0}} {n : ℕ} (h : IsZero (H X n)) : betti X n = 0 := by
  letI : Subsingleton (H X n) := ModuleCat.subsingleton_of_isZero h
  unfold betti
  rw [Module.finrank_zero_of_subsingleton] <;> rfl

def IsDisk (X : TopCat.{0}) : Prop :=
  PathConnectedSpace X ∧ ∀ n : ℕ, 0 < n → IsZero (H X n)

theorem IsDisk.euler {X : TopCat.{0}} (h : IsDisk X) : euler4 X = 1 := by
  letI := h.1
  unfold euler4 alt
  rw [betti_zero,betti_vanish (h.2 1 (by decide)),betti_vanish (h.2 2 (by decide)),
    betti_vanish (h.2 3 (by decide)),betti_vanish (h.2 4 (by decide))]
  norm_num

variable {X Y : TopCat.{0}} {V : ℕ → ModuleCat.{0} ℚ}

/-- V represents the relative groups of the pair. The connecting map
from degree five is zero for a pair of dimension at most four. -/
structure PairSequence (j : X ⟶ Y) (V : ℕ → ModuleCat.{0} ℚ) where
  proj : ∀ n, H Y n →ₗ[ℚ] V n
  delta : ∀ n, V (n+1) →ₗ[ℚ] H X n
  atPiece : ∀ n, ExactAt (delta n) ((chainsH n).map j).hom
  atSpace : ∀ n, ExactAt ((chainsH n).map j).hom (proj n)
  atRelative : ∀ n, ExactAt (proj (n+1)) (delta n)
  bottom : Function.Surjective (proj 0)
  top : delta 4 = 0
  finitePiece : ∀ n, FiniteDimensional ℚ (H X n)
  finiteSpace : ∀ n, FiniteDimensional ℚ (H Y n)
  finiteRelative : ∀ n, FiniteDimensional ℚ (V n)

variable {j : X ⟶ Y}

def relBetti (V : ℕ → ModuleCat.{0} ℚ) (n : ℕ) : ℤ := Module.finrank ℚ (V n)

namespace PairSequence

variable (P : PairSequence j V)

def r (n : ℕ) : ℤ := Module.finrank ℚ (LinearMap.range (P.delta n))

private theorem rank (n : ℕ) :
    betti Y n - betti X n =
      (Module.finrank ℚ (LinearMap.range (P.proj n)) : ℤ) - P.r n := by
  letI := P.finitePiece n
  letI := P.finiteSpace n
  let t := LinearMap.range ((chainsH n).map j).hom
  have a : Module.finrank ℚ (LinearMap.range (P.delta n)) + Module.finrank ℚ t =
      Module.finrank ℚ (H X n) := by
    first
    | exact exactAt_rank_add (P.atPiece n)
    | exact (exactAt_rank_add (P.atPiece n)).symm
    | simpa only [Nat.add_comm] using exactAt_rank_add (P.atPiece n)
    | simpa only [Nat.add_comm] using (exactAt_rank_add (P.atPiece n)).symm
  have b : Module.finrank ℚ t + Module.finrank ℚ (LinearMap.range (P.proj n)) =
      Module.finrank ℚ (H Y n) := by
    first
    | exact exactAt_rank_add (P.atSpace n)
    | exact (exactAt_rank_add (P.atSpace n)).symm
    | simpa only [Nat.add_comm] using exactAt_rank_add (P.atSpace n)
    | simpa only [Nat.add_comm] using (exactAt_rank_add (P.atSpace n)).symm
  have ax : P.r n + (Module.finrank ℚ t : ℤ) = betti X n := by
    unfold r betti
    exact_mod_cast a
  have by' : (Module.finrank ℚ t : ℤ) +
      (Module.finrank ℚ (LinearMap.range (P.proj n)) : ℤ) = betti Y n := by
    unfold betti
    exact_mod_cast b
  omega

private theorem next_rank (n : ℕ) :
    betti Y (n+1) - betti X (n+1) = relBetti V (n+1) - P.r n - P.r (n+1) := by
  letI := P.finiteRelative (n+1)
  have h := exactAt_rank_add (P.atRelative n)
  rw [P.rank]
  unfold relBetti r
  omega

include P in
theorem euler : euler4 Y = euler4 X + alt (relBetti V) := by
  have h := P.rank 0
  rw [range_dim_of_surjective _ P.bottom] at h
  have he : P.r 4 = 0 := image_zero (P.delta 4) (fun x => by rw [P.top] <;> rfl)
  have a : betti Y 1 - betti X 1 = relBetti V 1 - P.r 0 - P.r 1 := P.next_rank 0
  have b : betti Y 2 - betti X 2 = relBetti V 2 - P.r 1 - P.r 2 := P.next_rank 1
  have c : betti Y 3 - betti X 3 = relBetti V 3 - P.r 2 - P.r 3 := P.next_rank 2
  have d : betti Y 4 - betti X 4 = relBetti V 4 - P.r 3 - P.r 4 := P.next_rank 3
  change betti Y 0 - betti X 0 = relBetti V 0 - P.r 0 at h
  unfold euler4 alt
  omega

end PairSequence

/-- Components index a basis of the exceptional divisor's H₂.
The topological identification of this basis is a separate input. -/
structure Exceptional (ι : Type*) (X : TopCat.{0}) where
  connected : PathConnectedSpace X
  basis : Module.Basis ι ℚ (H X 2)
  one : IsZero (H X 1)
  three : IsZero (H X 3)
  four : IsZero (H X 4)

theorem Exceptional.euler {ι : Type*} [Fintype ι] (E : Exceptional ι X) :
    euler4 X = (Fintype.card ι : ℤ) + 1 := by
  letI := E.connected
  have h : betti X 2 = (Fintype.card ι : ℤ) := by
    unfold betti
    rw [Module.finrank_eq_card_basis E.basis]
  unfold euler4 alt
  rw [betti_zero,betti_vanish E.one,h,betti_vanish E.three,betti_vanish E.four]
  ring

theorem replacement {ι : Type*} [Fintype ι] {F Z : TopCat.{0}} {k : F ⟶ Z}
    (E : Exceptional ι X) (A : PairSequence j V) (B : PairSequence k V) :
    euler4 Y - euler4 Z = (Fintype.card ι : ℤ) + 1 - euler4 F := by
  rw [A.euler,B.euler,E.euler]
  ring

end RationalHomology
end QHD.Deformation

#print axioms QHD.Deformation.RationalHomology.IsDisk.euler
#print axioms QHD.Deformation.RationalHomology.PairSequence.euler
#print axioms QHD.Deformation.RationalHomology.replacement
