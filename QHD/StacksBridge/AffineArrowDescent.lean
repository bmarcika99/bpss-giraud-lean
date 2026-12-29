import QHD.StacksBridge.AffineAction

/-! # Descending linear maps from the two affine rings

Agreement is tested only on sections coming from the two large opens.
Localization proves agreement on every principal open in the overlap.
The same argument detects equality of sheaf morphisms. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
open Stacks.AlgebraicGeometry.ModuleHomGlue

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {F G : X.Modules} {U V W : X.Opens}

namespace OpenAction

private def linearBelow (a : OpenAction F G W) (h : V ≤ W) (k : V ≤ U) :
    letI := moduleOfLE F k
    letI := moduleOfLE G k
    Γ(F,V) →ₗ[Γ(X,U)] Γ(G,V) :=
  letI := moduleOfLE F k
  letI := moduleOfLE G k
  { toFun := a.app V h
    map_add' := map_add _
    map_smul' := fun c x => a.linear V h (X.presheaf.map (homOfLE k).op c) x }

variable [F.IsQuasicoherent] [G.IsQuasicoherent]

theorem agree (a : OpenAction F G U) (b : OpenAction F G W)
    (hu : IsAffineOpen U) (k : W ≤ U)
    (h : ∀ x, b.app W le_rfl (res F k x) = res G k (a.app U le_rfl x))
    (V : X.Opens) (l : V ≤ W) : a.app V (l.trans k) = b.app V l := by
  have basic (r : Γ(X,U)) (d : X.basicOpen r ≤ W) :
      a.app (X.basicOpen r) (d.trans k) = b.app (X.basicOpen r) d := by
    letI := moduleOfLE F (d.trans k)
    letI := moduleOfLE G (d.trans k)
    letI hf := isLocalizedModule_restrictₗ F hu r rfl (d.trans k)
    letI hg := isLocalizedModule_restrictₗ G hu r rfl (d.trans k)
    have he : a.linearBelow (d.trans k) (d.trans k) = b.linearBelow d (d.trans k) := by
      apply IsLocalizedModule.linearMap_ext (Submonoid.powers r)
        (restrictₗ F (d.trans k)) (restrictₗ G (d.trans k))
      apply LinearMap.ext
      intro x
      change a.app _ (d.trans k) (res F (d.trans k) x) = b.app _ d (res F (d.trans k) x)
      calc
        _ = res G (d.trans k) (a.app U le_rfl x) := a.natural le_rfl (d.trans k) x
        _ = res G d (b.app W le_rfl (res F k x)) := by rw [h,res_res]
        _ = b.app _ d (res F (d.trans k) x) := by rw [← b.natural,res_res]
    ext x
    exact LinearMap.congr_fun he x
  ext x
  apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
  intro p hp
  obtain ⟨r,hr,hp'⟩ := hu.exists_basicOpen_le (⟨p,hp⟩ : V) (k (l hp))
  refine ⟨X.basicOpen r,hr,hp',?_⟩
  change res G hr (a.app V (l.trans k) x) = res G hr (b.app V l x)
  rw [← a.natural,← b.natural,basic r (hr.trans l)]

theorem determined (a b : OpenAction F G U) (hu : IsAffineOpen U)
    (e : ∀ x, a.app U le_rfl x = b.app U le_rfl x)
    (V : X.Opens) (l : V ≤ U) : a.app V l = b.app V l := by
  refine a.agree b hu le_rfl ?_ V l
  intro x
  exact (b.natural le_rfl le_rfl x).trans (congrArg (res G le_rfl) (e x).symm)

end OpenAction

namespace Cover

variable (C : Cover X)

private def sides : ULift.{u} Bool → X.Opens
  | ⟨false⟩ => C.U
  | ⟨true⟩ => C.V

private theorem covers_sides : ⨆ b, C.sides b = ⊤ := by
  apply top_unique
  rw [← C.covers]
  exact sup_le (le_iSup C.sides ⟨false⟩) (le_iSup C.sides ⟨true⟩)

private def actions (l : OpenAction F G C.U) (r : OpenAction F G C.V) :
    ∀ b, OpenAction F G (C.sides b)
  | ⟨false⟩ => l
  | ⟨true⟩ => r

private theorem glue_actions (l : OpenAction F G C.U) (r : OpenAction F G C.V)
    (e : ∀ W (h : W ≤ C.U) (k : W ≤ C.V), l.app W h = r.app W k) :
    ∃ φ : F ⟶ G, φ.app C.U = l.app C.U le_rfl ∧ φ.app C.V = r.app C.V le_rfl := by
  have he : ∀ (i j : ULift.{u} Bool) (W : X.Opens)
      (a : W ≤ C.sides i) (b : W ≤ C.sides j),
      (C.actions l r i).app W a = (C.actions l r j).app W b := by
    rintro ⟨i⟩ ⟨j⟩
    cases i <;> cases j <;> intro W a b
    · rfl
    · exact e W a b
    · exact (e W b a).symm
    · rfl
  obtain ⟨φ,hφ,_⟩ := existsUnique_hom_of_cover_app (M := F) (N := G) C.covers_sides
    (fun b => (C.actions l r b).app)
    (fun b => (C.actions l r b).linear)
    (fun b _ _ h k => (C.actions l r b).natural h k) he
  exact ⟨φ,hφ ⟨false⟩ C.U le_rfl,hφ ⟨true⟩ C.V le_rfl⟩

variable [F.IsQuasicoherent] [G.IsQuasicoherent]

theorem hom_ext {φ ψ : F ⟶ G}
    (hu : ∀ x, φ.app C.U x = ψ.app C.U x) (hv : ∀ x, φ.app C.V x = ψ.app C.V x) :
    φ = ψ := by
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  have h : (W ⊓ C.U) ⊔ (W ⊓ C.V) = W := by
    rw [← inf_sup_left,C.covers] <;> simp
  have loc (T : X.Opens) (ht : IsAffineOpen T) (he : ∀ s, φ.app T s = ψ.app T s) :
      φ.app (W ⊓ T) = ψ.app (W ⊓ T) :=
    OpenAction.determined (.ofHom φ T) (.ofHom ψ T) ht he _ inf_le_right
  apply unique G h
  · rw [← app_res,← app_res,loc _ C.affineU hu]
  · rw [← app_res,← app_res,loc _ C.affineV hv]

theorem descend_arrow (ho : IsAffineOpen (C.U ⊓ C.V))
    (l : Γ(F,C.U) →ₗ[Γ(X,C.U)] Γ(G,C.U))
    (r : Γ(F,C.V) →ₗ[Γ(X,C.V)] Γ(G,C.V))
    (q : Γ(F,C.U ⊓ C.V) →ₗ[Γ(X,C.U ⊓ C.V)] Γ(G,C.U ⊓ C.V))
    (hl : ∀ x, res G (inf_le_left : C.U ⊓ C.V ≤ C.U) (l x) =
      q (res F inf_le_left x))
    (hr : ∀ x, res G (inf_le_right : C.U ⊓ C.V ≤ C.V) (r x) =
      q (res F inf_le_right x)) :
    ∃ φ : F ⟶ G, (∀ x, φ.app C.U x = l x) ∧ (∀ y, φ.app C.V y = r y) := by
  obtain ⟨a,ha⟩ := OpenAction.extend C.affineU l
  obtain ⟨b,hb⟩ := OpenAction.extend C.affineV r
  obtain ⟨d,hd⟩ := OpenAction.extend ho q
  have ae := a.agree d C.affineU inf_le_left (fun x => by rw [hd,ha,hl])
  have be := b.agree d C.affineV inf_le_right (fun x => by rw [hd,hb,hr])
  obtain ⟨φ,u,v⟩ := C.glue_actions a b
    (fun W h k => (ae W (le_inf h k)).trans (be W (le_inf h k)).symm)
  exact ⟨φ,fun x => by rw [u,ha],fun y => by rw [v,hb]⟩

end Cover
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.OpenAction.agree
#print axioms QHD.StacksBridge.OpenCech.Cover.hom_ext
#print axioms QHD.StacksBridge.OpenCech.Cover.descend_arrow
