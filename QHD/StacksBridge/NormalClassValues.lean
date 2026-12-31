import QHD.StacksBridge.SmoothDiagonalPowers
import QHD.StacksBridge.SegreCoordinateRings
import QHD.StacksBridge.GenericBundleValues

/-! # Rational values of normal classes commute with a change of rectangle -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  [Algebra K X.functionField] {p : X ⟶ Spec (.of K)} [IsSeparated p] [Smooth p]
  {q : ℕ} {v : ∀ (U : X.Opens) [Nonempty U],
    localH p (sym p.relativeDifferentials q) U →ₗ[K] genericForms X.functionField q}
  {A B C D : X.affineOpens} [Nonempty A.val] [Nonempty B.val] [Nonempty C.val] [Nonempty D.val]

abbrev classValue (v : ∀ (U : X.Opens) [Nonempty U],
    localH p (sym p.relativeDifferentials q) U →ₗ[K] genericForms X.functionField q)
    (A B : X.affineOpens) [Nonempty A.val] [Nonempty B.val]
    (z : ↥(diagIdeal p (rectangle p A B) ^ q)) : genericForms X.functionField q :=
  v (onDiag p A B) (localClass p (rectangle p A B) q z)

theorem classValue_times (hp : Coefficients (RingHom.id K) p)
    (hv : Displays p (sym p.relativeDifferentials q) v)
    (r : Γ(pullback p p,(rectangle p A B).val))
    (z w : ↥(diagIdeal p (rectangle p A B) ^ q)) (hr : w.val = r * z.val) :
    classValue v A B w =
      diagonalMul K X.functionField (rectValue A B hp r) • classValue v A B z := by
  unfold classValue
  rw [class_mul p _ q r z w hr, hv.2.2, rect_diagonal A B hp]

theorem classValue_same (hp : Coefficients (RingHom.id K) p)
    (hv : Displays p (sym p.relativeDifferentials q) v)
    (z w : ↥(diagIdeal p (rectangle p A B) ^ q))
    (c : X.functionField ⊗[K] X.functionField)
    (hc : c * rectValue A B hp z.val = rectValue A B hp w.val) :
    classValue v A B w = diagonalMul K X.functionField c • classValue v A B z := by
  obtain ⟨r, s, hs, e⟩ := tensor_clear A B hp c
  have hw : r * z.val = s * w.val := by
    apply rect_inj A B hp
    rw [map_mul, map_mul, e, mul_assoc, hc]
  let t : ↥(diagIdeal p (rectangle p A B) ^ q) := ⟨r * z.val, Ideal.mul_mem_left _ _ z.property⟩
  have h := (classValue_times hp hv s w t hw).symm.trans (classValue_times hp hv r z t rfl)
  rw [e, map_mul, mul_smul] at h
  have b (u : genericForms X.functionField q) :
      (diagonalMul K X.functionField (rectValue A B hp s))⁻¹ •
        (diagonalMul K X.functionField (rectValue A B hp s) • u) = u := by
    rw [← mul_smul, inv_mul_cancel₀ hs, one_smul]
  exact (b _).symm.trans ((congrArg
    (fun u : genericForms X.functionField q =>
      (diagonalMul K X.functionField (rectValue A B hp s))⁻¹ • u) h).trans (b _))

theorem classValue_shrink (hp : Coefficients (RingHom.id K) p)
    (hv : Displays p (sym p.relativeDifferentials q) v)
    (l : C.val ≤ A.val) (k : D.val ≤ B.val) (z : ↥(diagIdeal p (rectangle p A B) ^ q)) :
    ∃ t : ↥(diagIdeal p (rectangle p C D) ^ q),
      rectValue C D hp t.val = rectValue A B hp z.val ∧ classValue v C D t = classValue v A B z := by
  let h := rectangle_le p A B l k
  let t : ↥(diagIdeal p (rectangle p C D) ^ q) :=
    ⟨_, Stacks.Conormal.map_mem_chartIdeal_pow (pullback.diagonal p)
      (U := rectangle p A B) (V := rectangle p C D) h q z.property⟩
  refine ⟨t, rect_restrict A B hp l k z.val, ?_⟩
  unfold classValue
  rw [← class_res p (U := rectangle p A B) (V := rectangle p C D) h q z t rfl]
  exact hv.2.1 _ _ _ _

/-- A common affine neighbourhood of the generic point suffices. The
argument uses no affineness assertion about arbitrary intersections. -/
theorem classValue_transition (hp : Coefficients (RingHom.id K) p)
    (hv : Displays p (sym p.relativeDifferentials q) v)
    (z : ↥(diagIdeal p (rectangle p A B) ^ q)) (w : ↥(diagIdeal p (rectangle p C D) ^ q))
    (c : X.functionField ⊗[K] X.functionField)
    (hc : c * rectValue A B hp z.val = rectValue C D hp w.val) :
    classValue v C D w = diagonalMul K X.functionField c • classValue v A B z := by
  have hη : genericPoint X ∈ ((A.val ⊓ B.val) ⊓ (C.val ⊓ D.val) : X.Opens) :=
    ⟨⟨meets_eta _, meets_eta _⟩, meets_eta _, meets_eta _⟩
  obtain ⟨V, ha, hV, l⟩ := exists_isAffineOpen_mem_and_subset hη
  let T : X.affineOpens := ⟨V,ha⟩
  letI : Nonempty T.val := ⟨⟨_, hV⟩⟩
  obtain ⟨z', hz, ez⟩ := classValue_shrink hp hv (C := T) (D := T)
    (l.trans (inf_le_left.trans inf_le_left)) (l.trans (inf_le_left.trans inf_le_right)) z
  obtain ⟨w', hw, ew⟩ := classValue_shrink hp hv (C := T) (D := T)
    (l.trans (inf_le_right.trans inf_le_left)) (l.trans (inf_le_right.trans inf_le_right)) w
  rw [← ez, ← ew]
  exact classValue_same hp hv z' w' c (by rw [hz, hw, hc])

end QHD.StacksBridge.Noether
