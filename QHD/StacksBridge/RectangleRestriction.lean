import QHD.StacksBridge.SegreRectangles

/-! # Restriction, diagonal specialization and clearing a tensor denominator -/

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
  (p : X ⟶ Spec (.of K)) (A B : X.affineOpens)

theorem rectangle_le {C D : X.affineOpens} (h : C.val ≤ A.val) (k : D.val ≤ B.val) :
    (rectangle p C D).val ≤ (rectangle p A B).val :=
  inf_le_inf ((pullback.fst p p).preimage_mono h) ((pullback.snd p p).preimage_mono k)

theorem restriction_square {Y : Scheme.{u}} (f : Y ⟶ X)
    {U V : X.Opens} {W T : Y.Opens} (h : W ≤ f ⁻¹ᵁ U)
    (k : T ≤ f ⁻¹ᵁ V) (l : V ≤ U) (m : T ≤ W) (x : Γ(X,U)) :
    Y.presheaf.map (homOfLE m).op (f.appLE U W h x) =
      f.appLE V T k (X.presheaf.map (homOfLE l).op x) := by
  have e : f.appLE U W h ≫ Y.presheaf.map (homOfLE m).op =
      X.presheaf.map (homOfLE l).op ≫ f.appLE V T k :=
    (f.appLE_map h (homOfLE m).op).trans (f.map_appLE k (homOfLE l).op).symm
  exact congrArg (fun z : Γ(X,U) ⟶ Γ(Y,T) => z x) e

theorem retraction_app {Y : Scheme.{u}} (i : X ⟶ Y) (f : Y ⟶ X) (e : i ≫ f = 𝟙 X)
    {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (k : i ⁻¹ᵁ V ≤ U) (x : Γ(X,U)) :
    i.app V (f.appLE U V h x) = X.presheaf.map (homOfLE k).op x := by
  have aux (g : X ⟶ X) (hg : g = 𝟙 X) (l : i ⁻¹ᵁ V ≤ g ⁻¹ᵁ U) :
      g.appLE U (i ⁻¹ᵁ V) l = X.presheaf.map (homOfLE k).op := by
    subst g
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
    change 𝟙 Γ(X,U) ≫ X.presheaf.map (homOfLE k).op =
      X.presheaf.map (homOfLE k).op
    exact Category.id_comp _
  have f' : f.appLE U V h ≫ i.app V = X.presheaf.map (homOfLE k).op := by
    rw [i.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact aux _ e _
  exact congrArg (fun z : Γ(X,U) ⟶ Γ(X,i ⁻¹ᵁ V) => z x) f'

variable [Algebra K X.functionField] {p}
  (hp : Coefficients (RingHom.id K) p) [Nonempty A.val] [Nonempty B.val]

theorem rect_restrict {C D : X.affineOpens} [Nonempty C.val] [Nonempty D.val]
    (h : C.val ≤ A.val) (k : D.val ≤ B.val) (z : Γ(pullback p p,(rectangle p A B).val)) :
    rectValue C D hp ((pullback p p).presheaf.map (homOfLE (rectangle_le p A B h k)).op z) =
      rectValue A B hp z := by
  let m := rectangle_le p A B h k
  suffices (rectValue C D hp).comp ((pullback p p).presheaf.map (homOfLE m).op).hom =
      rectValue A B hp from DFunLike.congr_fun this z
  apply rectangle_ext p A B
  · intro r
    rw [RingHom.comp_apply]
    have e : (pullback p p).presheaf.map (homOfLE m).op (fromLeft p A B r) =
        fromLeft p C D (X.presheaf.map (homOfLE h).op r) :=
      restriction_square (pullback.fst p p) inf_le_left inf_le_left h m r
    change rectValue C D hp ((pullback p p).presheaf.map _ (fromLeft p A B r)) = _
    rw [e, rect_left, rect_left, generic_res]
  · intro r
    rw [RingHom.comp_apply]
    have e : (pullback p p).presheaf.map (homOfLE m).op (fromRight p A B r) =
        fromRight p C D (X.presheaf.map (homOfLE k).op r) :=
      restriction_square (pullback.snd p p) inf_le_right inf_le_right k m r
    change rectValue C D hp ((pullback p p).presheaf.map _ (fromRight p A B r)) = _
    rw [e, rect_right, rect_right, generic_res]

theorem rect_diagonal (z : Γ(pullback p p,(rectangle p A B).val)) :
    generic X (onDiag p A B) ((pullback.diagonal p).app (rectangle p A B).val z) =
      diagonalMul K X.functionField (rectValue A B hp z) := by
  suffices (generic X (onDiag p A B)).comp ((pullback.diagonal p).app (rectangle p A B).val).hom =
      (diagonalMul K X.functionField).toRingHom.comp (rectValue A B hp)
    from DFunLike.congr_fun this z
  apply rectangle_ext p A B
  · intro r
    have le : onDiag p A B ≤ A.val := (onDiag_eq p A B).le.trans inf_le_left
    have e : (pullback.diagonal p).app (rectangle p A B).val (fromLeft p A B r) =
        X.presheaf.map (homOfLE le).op r :=
      retraction_app (pullback.diagonal p) (pullback.fst p p)
        (pullback.diagonal_fst p) inf_le_left le r
    change generic X (onDiag p A B) ((pullback.diagonal p).app _ (fromLeft p A B r)) =
      diagonalMul K X.functionField (rectValue A B hp (fromLeft p A B r))
    rw [e, generic_res, rect_left]
    exact (mul_one _).symm
  · intro r
    have le : onDiag p A B ≤ B.val := (onDiag_eq p A B).le.trans inf_le_right
    have e : (pullback.diagonal p).app (rectangle p A B).val (fromRight p A B r) =
        X.presheaf.map (homOfLE le).op r :=
      retraction_app (pullback.diagonal p) (pullback.snd p p)
        (pullback.diagonal_snd p) inf_le_right le r
    change generic X (onDiag p A B) ((pullback.diagonal p).app _ (fromRight p A B r)) =
      diagonalMul K X.functionField (rectValue A B hp (fromRight p A B r))
    rw [e, generic_res, rect_right]
    exact (one_mul _).symm

theorem rect_scalar (k : K) :
    rectValue A B hp (fromLeft p A B (sectionScalar p A.val k)) =
      algebraMap K (X.functionField ⊗[K] X.functionField) k := by
  rw [rect_left, show generic X A.val (sectionScalar p A.val k) = algebraMap K X.functionField k
    from constants hp A.val k] <;> rfl

theorem rational_clear (z : X.functionField) :
    ∃ a b : Γ(X,A.val), generic X A.val b ≠ 0 ∧ generic X A.val a = generic X A.val b * z := by
  letI : IsDomain Γ(X,A.val) := IsIntegral.component_integral _
  letI := (generic X A.val).toAlgebra
  letI := generic_fraction A.property
  obtain ⟨r, s, hs, e⟩ := IsFractionRing.div_surjective Γ(X,A.val) z
  have hn : generic X A.val s ≠ 0 := fun h =>
    mem_nonZeroDivisors_iff_ne_zero.mp hs (generic_injective (X := X) A.val (h.trans (map_zero (generic X A.val)).symm))
  change generic X A.val r / generic X A.val s = z at e
  exact ⟨r, s, hn, ((div_eq_iff hn).mp e).trans (mul_comm _ _)⟩

/-- An arbitrary tensor of rational functions can be cleared by a
denominator whose restriction to the generic point of the diagonal
is nonzero, even if the tensor product has zero divisors. -/
theorem tensor_clear (c : X.functionField ⊗[K] X.functionField) :
    ∃ r s : Γ(pullback p p,(rectangle p A B).val),
      diagonalMul K X.functionField (rectValue A B hp s) ≠ 0 ∧
        rectValue A B hp r = rectValue A B hp s * c := by
  induction c using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨a, b, hb, ha⟩ := rational_clear A x
    obtain ⟨u, v, hv, hu⟩ := rational_clear B y
    have f (i j) : rectValue A B hp (fromLeft p A B i * fromRight p A B j) =
        generic X A.val i ⊗ₜ[K] generic X B.val j := by
      rw [map_mul, rect_left, rect_right, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    refine ⟨fromLeft p A B a * fromRight p A B u, fromLeft p A B b * fromRight p A B v, ?_, ?_⟩
    · rw [f]; exact mul_ne_zero hb hv
    · rw [f, f, ha, hu, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy =>
    obtain ⟨a, b, hb, ha⟩ := hx
    obtain ⟨c, d, hd, hc⟩ := hy
    refine ⟨a * d + b * c, b * d, ?_, ?_⟩
    · rw [map_mul, map_mul]; exact mul_ne_zero hb hd
    · rw [map_add, map_mul, map_mul, map_mul, ha, hc]
      ring

end QHD.StacksBridge.Noether
