import QHD.StacksBridge.CechRepresentatives

/-! # The linear boundary and its naturality

Use the action of Γ(X, O) first. This avoids inferring linearity of
a map from exactness of a sequence of underlying abelian groups.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {B : Cover X} {F G : X.Modules} {U V : X.Opens}

abbrev scalars (X : Scheme.{u}) (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

abbrev sections (F : X.Modules) (U : X.Opens) : ModuleCat.{u} Γ(X, ⊤) :=
  (ModuleCat.restrictScalars (scalars X U)).obj ((ev X U).obj F)

theorem res_smul (F : X.Modules) (h : U ≤ V) (r : Γ(X, ⊤)) (x : Γ(F, V)) :
    res F h (scalars X V r • x) = scalars X U r • res F h x := by
  have he : X.presheaf.map (homOfLE h).op (scalars X V r) = scalars X U r := by
    change X.presheaf.map (homOfLE h).op
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op r) = _
    rw [← CommRingCat.comp_apply,← Functor.map_comp] <;> rfl
  unfold res
  rw [Scheme.Modules.map_smul,he]

theorem Represents.smul {S : ShortComplex X.Modules} {z : Γ(S.X₁, B.over)}
    {c : Γ(S.X₃, ⊤)} (h : Represents B S z c) (r : Γ(X, ⊤)) :
    Represents B S (scalars X B.over r • z) (r • c) := by
  obtain ⟨a,b,e,f,g⟩ := h
  refine ⟨scalars X B.U r • a,scalars X B.V r • b,?_,?_,?_⟩
  · rw [res_smul,res_smul,← smul_sub,e,Scheme.Modules.Hom.app_smul]
  · rw [Scheme.Modules.Hom.app_smul,f]
    exact (S.X₃.map_smul (homOfLE B.u) r c).symm
  · rw [Scheme.Modules.Hom.app_smul,g]
    exact (S.X₃.map_smul (homOfLE B.v) r c).symm

variable (B F)

private def representative (z : Γ(F, B.over)) : Γ((bundle F).X₃, ⊤) :=
  Classical.choose (represents_exists B (bundle F) z)

private theorem representative_spec (z : Γ(F, B.over)) :
    Represents B (bundle F) z (representative B F z) :=
  Classical.choose_spec (represents_exists B (bundle F) z)

def boundary : sections F B.over →ₗ[Γ(X, ⊤)] HOne F where
  toFun z := shift (bundle_exact F) (representative B F z)
  map_add' x y := by
    exact ((representative_spec B F (x+y)).independent
      ((representative_spec B F x).add (representative_spec B F y))
      (bundle_exact F)).trans (map_add (shift (bundle_exact F)) _ _)
  map_smul' r x := by
    exact ((representative_spec B F (scalars X B.over r • x)).independent
      ((representative_spec B F x).smul r) (bundle_exact F)).trans (map_smul (shift (bundle_exact F)) r _)

theorem boundary_eq {z : Γ(F, B.over)} {c : Γ((bundle F).X₃, ⊤)}
    (h : Represents B (bundle F) z c) :
    boundary B F z = shift (bundle_exact F) c :=
  (representative_spec B F z).independent h (bundle_exact F)

theorem boundary_kernel (z : Γ(F, B.over)) :
    boundary B F z = 0 ↔ Difference B F z :=
  (representative_spec B F z).kernel (bundle_exact F)

theorem boundary_onto [F.IsQuasicoherent] : Function.Surjective (boundary B F) := by
  intro y
  obtain ⟨c,hc⟩ := shift_onto (bundle_exact F) y
  obtain ⟨z,hz⟩ := represent_section B (bundle_exact F) c
  exact ⟨z,(boundary_eq B F hz).trans hc⟩

variable {F}

theorem boundary_natural (φ : F ⟶ G) (z : Γ(F, B.over)) :
    boundary B G (φ.app B.over z) = onHOne φ (boundary B F z) := by
  have h := (representative_spec B F z).map (ladder φ)
  exact (boundary_eq B G h).trans (shift_natural (bundle_exact F)
    (bundle_exact G) (ladder φ) (representative B F z))

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.boundary_kernel
#print axioms QHD.StacksBridge.OpenCech.boundary_onto
#print axioms QHD.StacksBridge.OpenCech.boundary_natural
