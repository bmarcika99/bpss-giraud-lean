import QHD.StacksBridge.CompactComparison
import QHD.Deformation.SmoothCharts

/-! # Positivity of the intrinsic derivation-lifting defect

This standalone comparison is shared by the canonical resolution proof and
its earlier obstruction interfaces. It needs no logarithmic obstruction
criterion. -/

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

end QHD.StacksBridge

#print axioms QHD.StacksBridge.intrinsic_defect_positive
