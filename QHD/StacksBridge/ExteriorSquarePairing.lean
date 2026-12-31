import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraBundleStalk
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImage
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.DifferentialForms

/-! # Descending an alternating pairing of sections to the exterior square -/

noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TopologicalSpace

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf
  AlgebraicGeometry.Scheme.Modules

section Algebra

variable {R S M N P Q : Type u} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]

def alternatingPair (b : M → M → N)
    (al : ∀ x y z, b (x + y) z = b x z + b y z)
    (ar : ∀ x y z, b x (y + z) = b x y + b x z)
    (sl : ∀ (c : R) x y, b (c • x) y = c • b x y)
    (sr : ∀ (c : R) x y, b x (c • y) = c • b x y)
    (alt : ∀ x, b x x = 0) : M [⋀^Fin 2]→ₗ[R] N where
  toFun v := b (v 0) (v 1)
  map_update_add' v i x y := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [Function.update, al, ar]
  map_update_smul' v i c x := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp [Function.update, sl, sr]
  map_eq_zero_of_eq' v i j h ne := by
    have e : v 0 = v 1 := by
      rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.symm
    change b (v 0) (v 1) = 0
    rw [e, alt]

theorem alternatingPair_restrict (φ : R →+* S) (a : M →ₛₗ[φ] P) (b : N →ₛₗ[φ] Q)
    (s : M [⋀^Fin 2]→ₗ[R] N) (t : P [⋀^Fin 2]→ₗ[S] Q)
    (h : ∀ v : Fin 2 → M, t (fun i => a (v i)) = b (s v)) (z : ⋀[R]^2 M) :
    exteriorPower.alternatingMapLinearEquiv t (ExteriorAlgebra.powMapₛₗ 2 φ a z) =
      b (exteriorPower.alternatingMapLinearEquiv s z) := by
  have hz : z ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R 2 (M := M))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    rw [ExteriorAlgebra.powMapₛₗ_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, h]
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, hx]

end Algebra

variable {X : Scheme.{u}}

abbrev pairingSections (F : X.Modules) :
    PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat) :=
  _root_.SheafOfModules.valPresheaf.{u, u, u} (Osharp := X.sheaf)
    (Opens.grothendieckTopology X) F

/-- The identity equivalence between site modules and scheme modules.  This makes the
category conversion explicit, so the sheafification adjunction and the scheme-level
forgetful functor can be composed without mixing their category instances. -/
noncomputable def siteModulesEquivalence (X : Scheme.{u}) :
    SheafOfModules X.ringCatSheaf ≌ X.Modules where
  functor :=
    { obj := fun M => M
      map := fun f => f }
  inverse :=
    { obj := fun M => M
      map := fun f => f }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The sheafification adjunction, transported to the category `X.Modules`. -/
noncomputable def pairingAdjunction (X : Scheme.{u}) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj) ⋙
      (siteModulesEquivalence X).functor) ⊣
      Scheme.Modules.toPresheafOfModules X := by
  let a :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).ofNatIsoRight
      ((Functor.isoWhiskerLeft (SheafOfModules.forget X.ringCatSheaf)
          (PresheafOfModules.restrictScalarsId X.ringCatSheaf.obj)) ≪≫
        Functor.rightUnitor _)
  exact a.comp (siteModulesEquivalence X).toAdjunction

abbrev squarePresheaf (F : X.Modules) :
    PresheafOfModules (X.sheaf.obj ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.extPow 2 (pairingSections F)

/-- The exterior-square sheaf is the sheafification of its sectionwise exterior power,
transported to `X.Modules` along the identity equivalence of module categories. -/
def squareSheafIso (F : X.Modules) : Scheme.Modules.exteriorPower F 2 ≅
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj) ⋙
      (siteModulesEquivalence X).functor).obj (squarePresheaf F) :=
  (siteModulesEquivalence X).functor.mapIso
    (_root_.SheafOfModules.exteriorPowerSheafifyIso.{u, u, u}
      (Opens.grothendieckTopology X)
      (_root_.SheafOfModules.algebras (Opens.grothendieckTopology X)
        (Osharp := X.sheaf) F) 2)

def squareSection (F : X.Modules) (U : X.Opens)
    (v : Fin 2 → (pairingSections F).obj (op U)) :
    (Scheme.Modules.exteriorPower F 2).val.obj (op U) :=
  (squareSheafIso F).inv.val.app (op U)
    (((pairingAdjunction X).unit.app (squarePresheaf F)).app (op U)
      (exteriorPower.ιMulti Γ(X,U) 2 v))

def descendPairing (F G : X.Modules) (t : squarePresheaf F ⟶ pairingSections G) :
    Scheme.Modules.exteriorPower F 2 ⟶ G :=
  (squareSheafIso F).hom ≫
    ((pairingAdjunction X).homEquiv (squarePresheaf F) G).symm t

theorem descendPairing_apply (F G : X.Modules)
    (t : squarePresheaf F ⟶ pairingSections G)
    (U : X.Opens) (v : Fin 2 → (pairingSections F).obj (op U)) :
    (descendPairing F G t).val.app (op U) (squareSection F U v) =
      t.app (op U) (exteriorPower.ιMulti Γ(X,U) 2 v) := by
  have h : (pairingAdjunction X).homEquiv (squarePresheaf F) G
      ((squareSheafIso F).inv ≫ descendPairing F G t) = t := by
    unfold descendPairing
    rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun g : squarePresheaf F ⟶ pairingSections G =>
    g.app (op U) (exteriorPower.ιMulti Γ(X,U) 2 v)) h

end QHD.StacksBridge.HodgeComparison
