import QHD.StacksBridge.OpenSectionsBasic
import QHD.StacksBridge.AmbientCech
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Restrict

/-! # Extending a section map on an affine open

Use the tilde adjunction on Spec Γ(X,U). Transport the result back to
all subopens of U using the Stacks localApp construction. The agreement
on the original module of sections is part of the conclusion. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
open Stacks.AlgebraicGeometry.ModuleHomGlue

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {F G : X.Modules} {U V W : X.Opens}

structure OpenAction (F G : X.Modules) (U : X.Opens) where
  app : ∀ V : X.Opens, V ≤ U → (Γ(F,V) ⟶ Γ(G,V))
  linear : ∀ V h (c : Γ(X,V)) x, app V h (c • x) = c • app V h x
  natural : ∀ {V W} (h : V ≤ U) (k : W ≤ V) (x : Γ(F,V)),
    app W (k.trans h) (res F k x) = res G k (app V h x)

namespace OpenAction

def ofHom (φ : F ⟶ G) (U : X.Opens) : OpenAction F G U where
  app V _ := φ.app V
  linear _ _ c x := Scheme.Modules.Hom.app_smul φ c x
  natural _ k x := app_res φ k x

/-- The right adjoint is full on maps out of an object with invertible counit. -/
private theorem right_full_at {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) {Y Z : D}
    [IsIso (a.counit.app Y)] (g : R.obj Y ⟶ R.obj Z) :
    ∃ f : Y ⟶ Z, R.map f = g := by
  let f : Y ⟶ Z := inv (a.counit.app Y) ≫ (a.homEquiv (R.obj Y) Z).symm g
  have he : a.counit.app Y ≫ f = (a.homEquiv (R.obj Y) Z).symm g := by
    simp [f]
  refine ⟨f,?_⟩
  have h := congrArg (a.homEquiv (R.obj Y) Z) he
  rw [Equiv.apply_symm_apply] at h
  change a.unit.app (R.obj Y) ≫ R.map (a.counit.app Y ≫ f) = g at h
  rw [Functor.map_comp,← Category.assoc,a.right_triangle_components] at h
  exact (Category.id_comp (R.map f)).symm.trans h

open scoped ModuleCat.Algebra in
private theorem spec_hom {R : CommRingCat.{u}} (M N : (Spec R).Modules)
    [M.IsQuasicoherent] (b : Γ(M,⊤) →ₗ[R] Γ(N,⊤)) :
    ∃ φ : M ⟶ N, ∀ x : Γ(M,⊤), φ.app ⊤ x = b x := by
  let A := tilde.adjunction (R := R)
  letI : IsIso (A.counit.app M) := inferInstanceAs (IsIso M.fromTildeΓ)
  let g : moduleSpecΓFunctor.obj M ⟶ moduleSpecΓFunctor.obj N :=
    ModuleCat.ofHom (R := R) (X := Γ(M,⊤)) (Y := Γ(N,⊤)) b
  obtain ⟨φ,hφ⟩ := right_full_at A (Y := M) (Z := N) g
  refine ⟨φ,?_⟩
  intro x
  have h := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hφ) x
  change φ.app ⊤ x = b x at h
  exact h

private theorem localApp_transport {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (ψ : F.restrict j ⟶ G.restrict j) {T : Y.Opens} (e : j ''ᵁ T = U)
    (x : Γ(F,j ''ᵁ T)) :
    localApp j ψ e (F.presheaf.map (eqToHom e.symm).op x) =
      G.presheaf.map (eqToHom e.symm).op (appImage j ψ T x) := by
  subst U
  rw [localApp_image]
  simp

private theorem top_image (hU : IsAffineOpen U) : hU.fromSpec ''ᵁ ⊤ = U :=
  (Scheme.Hom.image_top_eq_opensRange _).trans hU.opensRange_fromSpec

open scoped ModuleCat.Algebra in
private def topEquiv (F : X.Modules) (hU : IsAffineOpen U) :
    Γ(F.restrict hU.fromSpec,⊤) ≃ₗ[Γ(X,U)] Γ(F,U) :=
  (restrictSectionsEquiv F hU ⊤).trans
    (sectionsCongrSelf F (top_image hU) (fromSpec_image_le hU ⊤))

open scoped ModuleCat.Algebra in
theorem extend [F.IsQuasicoherent] (hU : IsAffineOpen U)
    (b : Γ(F,U) →ₗ[Γ(X,U)] Γ(G,U)) :
    ∃ a : OpenAction F G U, ∀ x, a.app U le_rfl x = b x := by
  let j := hU.fromSpec
  let m := topEquiv F hU
  let n := topEquiv G hU
  let t := n.symm.toLinearMap.comp (b.comp m.toLinearMap)
  letI : (F.restrict hU.fromSpec).IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.restrictFunctor hU.fromSpec).obj F).IsQuasicoherent)
  obtain ⟨ψ,hψ⟩ := spec_hom (F.restrict hU.fromSpec) (G.restrict hU.fromSpec) t
  have e (V : X.Opens) (h : V ≤ U) : j ''ᵁ (j ⁻¹ᵁ V) = V :=
    image_preimage_eq_self j (h.trans (top_image hU).ge)
  let a : OpenAction F G U :=
    { app := fun V h => localApp j ψ (e V h)
      linear := fun V h => localApp_smul j ψ (e V h)
      natural := fun {V W} h k => localApp_map j ψ (e V h) (e W (k.trans h)) k }
  refine ⟨a,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := m.surjective x
  change localApp j ψ (e U le_rfl) (m y) = b (m y)
  rw [localApp_congr j ψ (e U le_rfl) (top_image hU)]
  have he : localApp j ψ (top_image hU) (m y) = n (ψ.app ⊤ y) :=
    localApp_transport j ψ (top_image hU) ((F.restrictAppIso j ⊤).hom y)
  rw [he,hψ]
  exact n.apply_symm_apply (b (m y))

end OpenAction
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.OpenAction.extend
