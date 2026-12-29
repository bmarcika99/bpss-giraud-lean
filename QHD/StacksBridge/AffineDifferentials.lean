import QHD.StacksBridge.TangentAction
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.SpecKaehlerEquiv

/-! # Differentials on an affine of a scheme over a field

Transport the affine comparison along the isomorphism on the base.
The ring of functions on the source stays fixed. We retain the formula
on universal differentials for comparison with the tangent action.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.OpenCech.Tangent

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}} {U : X.Opens}

open Stacks.AlgebraicGeometry.AffineDifferentials

private theorem compare (p : X ⟶ Spec (.of K)) (hu : IsAffineOpen U)
    [inst : Algebra K Γ(X,U)] (ψ : CommRingCat.of K ⟶ Γ(X,U))
    (hψ : ψ = CommRingCat.ofHom (algebraMap K Γ(X,U)))
    (fac : (Scheme.ΓSpecIso (.of K)).inv ≫ p.appLE ⊤ U le_top = ψ ≫ 𝟙 Γ(X,U)) :
    ∃ e : KaehlerDifferential K Γ(X,U) ≃ₗ[Γ(X,U)] Γ(p.relativeDifferentials,U),
      ∀ z, e (KaehlerDifferential.D K Γ(X,U) z) = diff p U z := by
  have ha : inst = ψ.hom.toAlgebra :=
    Algebra.algebra_ext _ _ fun k => by rw [hψ]; rfl
  subst ha
  let b := kaehlerToSections p ⊤ U le_top
  letI : IsIso b :=
    Stacks.AlgebraicGeometry.AffineDifferentialsIso.isIso_kaehlerToSections
      p hu le_top (isAffineOpen_top (Spec (.of K)))
  let b' := (ModuleCat.restrictScalars (CommRingCat.Hom.hom (𝟙 Γ(X,U)))).map b
  let g := CommRingCat.KaehlerDifferential.map fac ≫ b'
  have hb : Function.Bijective b'.hom :=
    have : IsIso b' := Functor.map_isIso (ModuleCat.restrictScalars (CommRingCat.Hom.hom (𝟙 Γ(X,U)))) b
    ConcreteCategory.bijective_of_isIso b'
  have hg : Function.Bijective g.hom :=
    hb.comp (CommRingCat.KaehlerDifferential.bijective_map fac)
  refine ⟨LinearEquiv.ofBijective g.hom hg,?_⟩
  intro z
  exact (congrArg (fun x => b.hom x)
    (CommRingCat.KaehlerDifferential.map_d fac z)).trans (kaehlerToSections_d p ⊤ U le_top z)

theorem affine_differentials (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    [Algebra K Γ(X,U)] (base : OverBase ρ f U) (hu : IsAffineOpen U) :
    ∃ e : KaehlerDifferential K Γ(X,U) ≃ₗ[Γ(X,U)]
        Γ((resolutionOver ρ f).relativeDifferentials,U),
      ∀ z, e (KaehlerDifferential.D K Γ(X,U) z) = diff (resolutionOver ρ f) U z := by
  refine compare (resolutionOver ρ f) hu (CommRingCat.ofHom (algebraMap K Γ(X,U))) rfl ?_
  rw [Category.comp_id]
  apply CommRingCat.hom_ext_iff.mpr
  apply RingHom.ext
  intro k
  change scalars X U ((resolutionOver ρ f).appTop ((Scheme.ΓSpecIso (.of K)).inv k)) =
    algebraMap K Γ(X,U) k
  rw [base_value,base k]

end QHD.StacksBridge.OpenCech.Tangent
