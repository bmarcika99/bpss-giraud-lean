import QHD.StacksBridge.AffineIsoDescent
import QHD.StacksBridge.KoszulSheaf
import StacksFrontier.AlgebraicGeometry.Assembly.Basic
import StacksFrontier.AlgebraicGeometry.Conormal.DegreeOne
import StacksFrontier.AlgebraicGeometry.RegularImmersion.ConormalSymmetricIso
import StacksFrontier.AlgebraicGeometry.Divisors.Relative.SmoothSection
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerFunctorial

/-! # The actual conormal algebra of the smooth diagonal -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct
open Stacks.Conormal

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))

theorem diagonal_quasiRegular [Smooth p] :
    Stacks.AlgebraicGeometry.RegularIdealSheaf.IsQuasiRegularImmersion (pullback.diagonal p) :=
  Stacks.AlgebraicGeometry.isQuasiRegularImmersion_of_isRegularImmersion _
    (Stacks.AlgebraicGeometry.isRegularImmersion_of_smooth_section
      (pullback.fst p p) (pullback.diagonal p) (pullback.diagonal_fst p))

/-- The isomorphism uses the degree-one identification by differentials
and the universal map from the symmetric algebra of the conormal sheaf.
The symmetric powers on the left are those of the Koszul sequences. -/
def smooth_layer_iso [Smooth p] (q : ℕ) :
    sym p.relativeDifferentials q ≅ Stacks.Conormal.conormalPiece (pullback.diagonal p) (q : ℤ) := by
  let i := pullback.diagonal p
  let c : p.relativeDifferentials ≅ Stacks.Conormal.conormalPiece i 1 :=
    Stacks.Tag08S2Assembly.relativeDifferentialsIsoDiagonalConormal p ≪≫ conormalDegreeOneIso i
  let e : sym p.relativeDifferentials q ≅ conormalSymPiece i (q : ℤ) :=
    (powerAlgebras p.relativeDifferentials).symmetric_isSymmetricAlgebra.pieceIsoOfIso
      (Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra X (Stacks.Conormal.conormalPiece i 1))
      c.hom (by infer_instance) (q : ℤ)
  have hIso : IsIso ((conormalSymmetricHom i).app (q : ℤ)) :=
    isIso_conormalSymmetricHom_app i (diagonal_quasiRegular p) (q : ℤ)
  exact e ≪≫ @asIso _ _ _ _ ((conormalSymmetricHom i).app (q : ℤ)) hIso

variable [IsSeparated p]

theorem closed_diagonal_chart (U : (pullback p p).affineOpens) :
    IsClosedImmersion ((pullback.diagonal p).resLE U.val
      ((pullback.diagonal p) ⁻¹ᵁ U.val) le_rfl) :=
  AlgebraicGeometry.isClosedImmersion_resLE_of_le_coborderRange _ _
    (conormalChartOfIsClosedImmersion (pullback.diagonal p) U).property

abbrev diagIdeal (U : (pullback p p).affineOpens) :=
  chartIdeal (pullback.diagonal p) U

def localClass [Smooth p] (U : (pullback p p).affineOpens) (q : ℕ) :
    ↥(diagIdeal p U ^ q) →+ Γ(sym p.relativeDifferentials q, (pullback.diagonal p) ⁻¹ᵁ U.val) :=
  ((OpenCech.sectionsIso (smooth_layer_iso p q).symm ((pullback.diagonal p) ⁻¹ᵁ U.val)).toLinearMap.toAddMonoidHom).comp
    ((conormalAlgebra (pullback.diagonal p)).localMap U (closed_diagonal_chart p U) q)

variable [Smooth p]

theorem class_onto (U : (pullback p p).affineOpens) (q : ℕ) :
    Function.Surjective (localClass p U q) :=
  (OpenCech.sectionsIso (smooth_layer_iso p q).symm ((pullback.diagonal p) ⁻¹ᵁ U.val)).surjective.comp
    ((conormalAlgebra (pullback.diagonal p)).localMap_surjective U (closed_diagonal_chart p U) q)

theorem class_zero (U : (pullback p p).affineOpens) (q : ℕ) (r : ↥(diagIdeal p U ^ q)) :
    localClass p U q r = 0 ↔ r.val ∈ diagIdeal p U ^ (q + 1) := by
  let e := OpenCech.sectionsIso (smooth_layer_iso p q).symm ((pullback.diagonal p) ⁻¹ᵁ U.val)
  have h (z) : e z = 0 ↔ z = 0 :=
    ⟨fun hz => e.injective (hz.trans (map_zero e).symm), fun hz => by rw [hz, map_zero]⟩
  exact (h ((conormalAlgebra (pullback.diagonal p)).localMap U (closed_diagonal_chart p U) q r)).trans
    ((conormalAlgebra (pullback.diagonal p)).localMap_eq_zero_iff U (closed_diagonal_chart p U) q r)

theorem class_mul (U : (pullback p p).affineOpens) (q : ℕ) (c : Γ(pullback p p,U.val))
    (r t : ↥(diagIdeal p U ^ q)) (e : t.val = c * r.val) :
    localClass p U q t = (pullback.diagonal p).app U.val c • localClass p U q r := by
  let f := OpenCech.sectionsIso (smooth_layer_iso p q).symm ((pullback.diagonal p) ⁻¹ᵁ U.val)
  exact (congrArg f ((conormalAlgebra (pullback.diagonal p)).localMap_smul U
    (closed_diagonal_chart p U) q c r t e)).trans (f.map_smul ((pullback.diagonal p).app U.val c) _)

theorem class_res {U V : (pullback p p).affineOpens} (h : V.val ≤ U.val)
    (q : ℕ) (r : ↥(diagIdeal p U ^ q)) (t : ↥(diagIdeal p V ^ q))
    (e : t.val = (pullback p p).presheaf.map (homOfLE h).op r.val) :
    OpenCech.res (sym p.relativeDifferentials q) ((pullback.diagonal p).preimage_mono h)
      (localClass p U q r) = localClass p V q t := by
  let l := (pullback.diagonal p).preimage_mono h
  let g := smooth_layer_iso p q
  exact (OpenCech.sectionsIso_res g.symm l
    ((conormalAlgebra (pullback.diagonal p)).localMap U (closed_diagonal_chart p U) q r)).symm.trans
      (congrArg (OpenCech.sectionsIso g.symm ((pullback.diagonal p) ⁻¹ᵁ V.val))
        ((conormalAlgebra (pullback.diagonal p)).localMap_naturality U V h l
          (closed_diagonal_chart p U) (closed_diagonal_chart p V) q r t e))

end QHD.StacksBridge.Noether
