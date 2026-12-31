import QHD.StacksBridge.AnalyticPoleGrowth
import QHD.StacksBridge.IntegralCoordinateBounds
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.NoetherNormalization

/-! # Growth on a Noether normalization of an affine open

A single choice of coordinates works for every holomorphic function
with algebraic poles. Only the exponent depends on the function.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000

variable {Y : Scheme.{0}} (r : Y ⟶ complexSpec) (U : Y.Opens)

/-- Evaluation of a regular function at a complex point of the open. -/
abbrev chartValue (x : domain r (𝟙 complexSpec) U) : Γ(Y,U) →+* ℂ :=
  value x.val.hom (U := U) x.property

theorem affine_finite_projection [LocallyOfFiniteType r] [Nonempty U] (hU : IsAffineOpen U) :
    ∃ (s : ℕ) (g : MvPolynomial (Fin s) ℂ →+* Γ(Y,U)),
      Function.Injective g ∧ g.Finite ∧
        ∀ (c : ℂ) x, chartValue r U x (g (MvPolynomial.C c)) = c := by
  let ρ : ℂ →+* Γ(Y,U) :=
    (r.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  letI : Algebra ℂ Γ(Y,U) := ρ.toAlgebra
  letI : Algebra.FiniteType ℂ Γ(Y,U) :=
    show ρ.FiniteType from
      (r.finiteType_appLE (isAffineOpen_top complexSpec) hU le_top).comp
        (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of ℂ)).inv.hom
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  obtain ⟨s, g, hi, hg⟩ := exists_finite_inj_algHom_of_fg ℂ Γ(Y,U)
  refine ⟨s, g.toRingHom, hi, hg, ?_⟩
  intro c x
  have he : g.toRingHom (MvPolynomial.C c) = ρ c := g.commutes c
  rw [he]
  exact (value_base (U := U) x.val x.property
    ((Scheme.ΓSpecIso (.of ℂ)).inv c)).trans (constants_identity c)

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
  {W : (complexScheme p).Opens}

theorem growth_on_finite_projection (hp : IsProjectiveMorphism p) (hW : IsAffineOpen W)
    {s : ℕ} (g : MvPolynomial (Fin s) ℂ →+* Γ(complexScheme p,W)) (hg : g.Finite)
    (hc : ∀ (c : ℂ) x, chartValue (complexProjection p) W x (g (MvPolynomial.C c)) = c) :
    letI := smoothSurfaceAtlas p eqd hd
    let f := holomorphicMap p eqd hd
    ∀ z : holoRing (holoOpen f W), HasAlgebraicPoles f W z →
      HasPowerGrowth (fun x => projectionHeight
        (projectedPoint (chartValue (complexProjection p) W) g x)) z.val := by
  letI := smoothSurfaceAtlas p eqd hd
  refine fun z hz => ?_
  exact projective_pole_growth p eqd hd hp hW z hz
    (fun x => projectionHeight (projectedPoint (chartValue (complexProjection p) W) g x))
    (fun _ => le_max_left _ _)
    (regular_growth_of_finite_projection (chartValue (complexProjection p) W) g hg hc)

theorem exists_projection_with_growth (hp : IsProjectiveMorphism p) [Nonempty W]
    (hW : IsAffineOpen W) :
    letI := smoothSurfaceAtlas p eqd hd
    let f := holomorphicMap p eqd hd
    let v := chartValue (complexProjection p) W
    ∃ (s : ℕ) (g : MvPolynomial (Fin s) ℂ →+* Γ(complexScheme p,W)),
      Function.Injective g ∧ g.Finite ∧ (∀ (c : ℂ) x, v x (g (MvPolynomial.C c)) = c) ∧
      ∀ z : holoRing (holoOpen f W), HasAlgebraicPoles f W z →
        HasPowerGrowth (fun x => projectionHeight (projectedPoint v g x)) z.val := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := complex_projection_smooth p
  obtain ⟨s, g, hi, hg, hc⟩ := affine_finite_projection (complexProjection p) W hW
  exact ⟨s, g, hi, hg, hc, growth_on_finite_projection p eqd hd hp hW g hg hc⟩

end QHD.StacksBridge.Analytification
