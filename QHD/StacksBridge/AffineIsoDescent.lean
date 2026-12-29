import QHD.StacksBridge.AffineExactness
import QHD.StacksBridge.CechRepresentatives

/-! # Gluing affine linear equivalences

Descent of the inverse follows from the same two restriction equations. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
universe u

namespace QHD.StacksBridge.OpenCech
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {F G : X.Modules} {U V : X.Opens}

def sectionsIso (a : F ≅ G) (U : X.Opens) : Γ(F,U) ≃ₗ[Γ(X,U)] Γ(G,U) where
  toFun := a.hom.app U
  invFun := a.inv.app U
  left_inv x := by rw [← comp_apply,a.hom_inv_id] <;> rfl
  right_inv y := by rw [← comp_apply,a.inv_hom_id] <;> rfl
  map_add' := fun x y => map_add (a.hom.app U).hom x y
  map_smul' := fun b x => Scheme.Modules.Hom.app_smul a.hom b x

theorem sectionsIso_res (a : F ≅ G) (h : V ≤ U) (x : Γ(F,U)) :
    sectionsIso a V (res F h x) = res G h (sectionsIso a U x) :=
  app_res a.hom h x

private theorem inv_res (l : Γ(F,U) ≃ₗ[Γ(X,U)] Γ(G,U))
    (q : Γ(F,V) ≃ₗ[Γ(X,V)] Γ(G,V)) (h : V ≤ U)
    (e : ∀ x, res G h (l x) = q (res F h x)) (y : Γ(G,U)) :
    res F h (l.symm y) = q.symm (res G h y) := by
  apply q.injective
  rw [← e,l.apply_symm_apply,q.apply_symm_apply]

theorem Cover.descend_iso (C : Cover X) [F.IsQuasicoherent] [G.IsQuasicoherent]
    (ho : IsAffineOpen C.over)
    (l : Γ(F,C.U) ≃ₗ[Γ(X,C.U)] Γ(G,C.U))
    (r : Γ(F,C.V) ≃ₗ[Γ(X,C.V)] Γ(G,C.V))
    (q : Γ(F,C.over) ≃ₗ[Γ(X,C.over)] Γ(G,C.over))
    (hl : ∀ x, res G C.l (l x) = q (res F C.l x))
    (hr : ∀ x, res G C.r (r x) = q (res F C.r x)) :
    Nonempty (F ≅ G) := by
  obtain ⟨a,au,av⟩ := C.descend_arrow (F := F) (G := G) ho
    l.toLinearMap r.toLinearMap q.toLinearMap hl hr
  obtain ⟨b,bu,bv⟩ := C.descend_arrow (F := G) (G := F) ho
    l.symm.toLinearMap r.symm.toLinearMap q.symm.toLinearMap
    (inv_res l q C.l hl) (inv_res r q C.r hr)
  refine ⟨⟨a,b,C.hom_ext ?_ ?_,C.hom_ext ?_ ?_⟩⟩
  · intro x
    rw [comp_apply,au,bu]
    exact l.symm_apply_apply x
  · intro x
    rw [comp_apply,av,bv]
    exact r.symm_apply_apply x
  · intro y
    rw [comp_apply,bu,au]
    exact l.apply_symm_apply y
  · intro y
    rw [comp_apply,bv,av]
    exact r.apply_symm_apply y

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Cover.descend_iso
