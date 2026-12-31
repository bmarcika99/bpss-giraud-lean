import QHD.StacksBridge.CoordinateRings
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import QHD.StacksBridge.SegreDiagonalIdeal

/-! # Affine rectangles in the fibre square -/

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

def rectangle : (pullback p p).affineOpens :=
  ⟨(pullback.fst p p) ⁻¹ᵁ A.val ⊓ (pullback.snd p p) ⁻¹ᵁ B.val,
    IsAffineOpen.inf_preimage_of_isPullback (IsPullback.of_hasPullback p p)
      (isAffineOpen_top _) A.property le_top B.property le_top rfl⟩

abbrev onDiag := (pullback.diagonal p) ⁻¹ᵁ (rectangle p A B).val

theorem onDiag_eq : onDiag p A B = A.val ⊓ B.val := by
  ext x
  change ((pullback.diagonal p ≫ pullback.fst p p) x ∈ A.val ∧
    (pullback.diagonal p ≫ pullback.snd p p) x ∈ B.val) ↔ _
  rw [pullback.diagonal_fst, pullback.diagonal_snd] <;> rfl

instance onDiag_nonempty [Nonempty A.val] [Nonempty B.val] : Nonempty (onDiag p A B) := by
  rw [onDiag_eq]
  exact meet_nonempty _ _

abbrev fromLeft : Γ(X,A.val) ⟶ Γ(pullback p p,(rectangle p A B).val) :=
  (pullback.fst p p).appLE A.val (rectangle p A B).val inf_le_left

abbrev fromRight : Γ(X,B.val) ⟶ Γ(pullback p p,(rectangle p A B).val) :=
  (pullback.snd p p).appLE B.val (rectangle p A B).val inf_le_right

theorem rectangle_pushout :
    IsPushout (CommRingCat.ofHom (sectionScalar p A.val))
      (CommRingCat.ofHom (sectionScalar p B.val)) (fromLeft p A B) (fromRight p A B) := by
  have H := isPushout_appLE_of_isPullback (IsPullback.of_hasPullback p p)
    (isAffineOpen_top _) A.property le_top B.property le_top
    (rfl : (rectangle p A B).val = (pullback.fst p p) ⁻¹ᵁ A.val ⊓ (pullback.snd p p) ⁻¹ᵁ B.val)
  refine H.of_iso (Scheme.ΓSpecIso (.of K)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp [fromLeft]) (by simp [fromRight])
  · rw [Iso.refl_hom, Category.comp_id, ← cancel_epi (Scheme.ΓSpecIso (.of K)).inv,
      Iso.inv_hom_id_assoc]
    exact CommRingCat.hom_ext (RingHom.ext fun k => (sectionScalar_eq p A.val k).symm)
  · rw [Iso.refl_hom, Category.comp_id, ← cancel_epi (Scheme.ΓSpecIso (.of K)).inv,
      Iso.inv_hom_id_assoc]
    exact CommRingCat.hom_ext (RingHom.ext fun k => (sectionScalar_eq p B.val k).symm)

theorem rectangle_ext {T : Type u} [CommRing T]
    {f g : Γ(pullback p p,(rectangle p A B).val) →+* T}
    (l : ∀ a, f (fromLeft p A B a) = g (fromLeft p A B a))
    (r : ∀ b, f (fromRight p A B b) = g (fromRight p A B b)) : f = g := by
  have e : CommRingCat.ofHom f = CommRingCat.ofHom g :=
    (rectangle_pushout p A B).hom_ext (CommRingCat.hom_ext (RingHom.ext l))
      (CommRingCat.hom_ext (RingHom.ext r))
  exact congrArg CommRingCat.Hom.hom e

variable [Algebra K X.functionField] {p}
  (hp : Coefficients (RingHom.id K) p) [Nonempty A.val] [Nonempty B.val]

include hp in
/-- Both inclusions into the tensor square of the function field are
injective over K. In particular no geometric integrality is needed. -/
theorem rectangle_embedding :
    ∃ g : Γ(pullback p p,(rectangle p A B).val) →+* X.functionField ⊗[K] X.functionField,
      Function.Injective g ∧
      (∀ a, g (fromLeft p A B a) = generic X A.val a ⊗ₜ[K] (1 : X.functionField)) ∧
       ∀ b, g (fromRight p A B b) = (1 : X.functionField) ⊗ₜ[K] generic X B.val b := by
  letI := (sectionScalar p A.val).toAlgebra
  letI := (sectionScalar p B.val).toAlgebra
  let H := rectangle_pushout p A B
  let G := CommRingCat.isPushout_tensorProduct K Γ(X,A.val) Γ(X,B.val)
  let e := H.isoIsPushout _ _ G
  let a := functionMap hp A.val
  let b := functionMap hp B.val
  let f := Algebra.TensorProduct.map a b
  have hf : Function.Injective f := TensorProduct.map_injective_of_flat_flat
    a.toLinearMap b.toLinearMap (generic_injective (X := X) A.val) (generic_injective (X := X) B.val)
  refine ⟨f.toRingHom.comp e.hom.hom, hf.comp (ConcreteCategory.bijective_of_isIso e.hom).1,
    fun z => ?_, fun z => ?_⟩
  · have s : e.hom (fromLeft p A B z) = z ⊗ₜ[K] (1 : Γ(X,B.val)) :=
      congrArg (fun m : Γ(X,A.val) ⟶ CommRingCat.of (Γ(X,A.val) ⊗[K] Γ(X,B.val)) => m z)
        (IsPushout.inl_isoIsPushout_hom _ _ H G)
    change f (e.hom (fromLeft p A B z)) = _
    rw [s]
    change a z ⊗ₜ[K] b 1 = _
    rw [map_one] <;> rfl
  · have s : e.hom (fromRight p A B z) = (1 : Γ(X,A.val)) ⊗ₜ[K] z :=
      congrArg (fun m : Γ(X,B.val) ⟶ CommRingCat.of (Γ(X,A.val) ⊗[K] Γ(X,B.val)) => m z)
        (IsPushout.inr_isoIsPushout_hom _ _ H G)
    change f (e.hom (fromRight p A B z)) = _
    rw [s]
    change a 1 ⊗ₜ[K] b z = _
    rw [map_one] <;> rfl

def rectValue :
    Γ(pullback p p,(rectangle p A B).val) →+* X.functionField ⊗[K] X.functionField :=
  Classical.choose (rectangle_embedding A B hp)

theorem rect_inj : Function.Injective (rectValue A B hp) :=
  (Classical.choose_spec (rectangle_embedding A B hp)).1

theorem rect_left (r : Γ(X,A.val)) :
    rectValue A B hp (fromLeft p A B r) = generic X A.val r ⊗ₜ[K] 1 :=
  (Classical.choose_spec (rectangle_embedding A B hp)).2.1 r

theorem rect_right (r : Γ(X,B.val)) :
    rectValue A B hp (fromRight p A B r) = 1 ⊗ₜ[K] generic X B.val r :=
  (Classical.choose_spec (rectangle_embedding A B hp)).2.2 r

end QHD.StacksBridge.Noether
