import QHD.SmoothingObstruction
import QHD.StacksBridge.CompactComparison
import QHD.Deformation.SmoothCharts

/-!
# The intrinsic lifting obstruction for a surface smoothing

The special fibre of B is the same ring A over which the resolution is
taken. The comparison uses the quotient of Der_K(A,A) by specializations
of relative derivations of B. Its finite dimension and positivity are proved
separately. No ambient Jacobian data enter these statements.

The hypotheses still require the differential charts, the singular tangent
frame, the compactification comparisons, the ABC realization and the
logarithmic geometry of the resolution. Constructing them from a QHD smoothing
remains necessary for an unconditional theorem.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A B : Type u} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {F : Type w} [Field F]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {E : ι → X.IdealSheafData} {O S L T N : X.Modules}
    {π : B →ₐ[K] A} {t : B} {Y Z : SurfaceData K} {W : SurfaceData F} {e : ℤ}

theorem intrinsic_defect_positive [CharZero K] (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) :
    0 < (Module.finrank K (liftingQuotient π t) : ℤ) := by
  letI : Nontrivial (liftingQuotient π t) := P.nontrivial_of_cover frame charts
  letI : FiniteDimensional K (liftingQuotient π t) := cmp.lifting.1
  obtain ⟨x,hx⟩ := exists_ne (0 : liftingQuotient π t)
  have h : 0 < Module.finrank K (liftingQuotient π t) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩
  exact_mod_cast h

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f] [Algebra ℚ K] [CharZero K]
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

theorem intrinsic_defect_formula (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : LogGeometry (algebraMap K A) f E M O S L)
    (D : TangentRestriction G.component M S T N)
    (cmp : CompactComparison π t M f O T Y Z W e) :
    (Module.finrank K (liftingQuotient π t) : ℤ) =
      (hDim (algebraMap K A) f 1 S : ℤ) + M.matrixFramingSum + 2 * (e-1) :=
  defect_formula b R r G D (cmp.toGlobal b R G.rational)

/-- The strengthened bound records the dependence on the Euler number
even for a non-disk Milnor fibre. -/
theorem intrinsic_defect_bound (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : LogGeometry (algebraMap K A) f E M O S L)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) :
    0 < (Module.finrank K (liftingQuotient π t) : ℤ) ∧
      (Module.finrank K (liftingQuotient π t) : ℤ) ≤ 2 * (e-1) := by
  refine ⟨intrinsic_defect_positive P frame charts cmp,?_⟩
  rw [intrinsic_defect_formula b R r G D cmp]
  exact add_le_of_nonpos_left (logarithmic_bound r b R G)

theorem no_qhd_intrinsic (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : LogGeometry (algebraMap K A) f E M O S L)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) (disk : e = 1) : False := by
  obtain ⟨pos,upper⟩ := intrinsic_defect_bound b R r G D P frame charts cmp
  omega

end QHD.StacksBridge

#print axioms QHD.StacksBridge.intrinsic_defect_positive
#print axioms QHD.StacksBridge.intrinsic_defect_formula
#print axioms QHD.StacksBridge.intrinsic_defect_bound
#print axioms QHD.StacksBridge.no_qhd_intrinsic
