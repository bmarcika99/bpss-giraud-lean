import QHD.StacksBridge.AnalyticSheetCoordinates
import QHD.StacksBridge.AnalyticTraceDenominator
import QHD.StacksBridge.AnalyticNormalDescent
import QHD.StacksBridge.AnalyticCoefficientDescent

/-! # Descent of sections along a finite projection

Point detection and separation on an affine open allow the trace
construction. Apply its common denominator to *all* powers, so that
normality gives a regular section and analytic density gives equality.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000

variable {Y : Scheme.{0}} (r : Y ⟶ complexSpec) {U : Y.Opens}

/-- The remaining local assertion about the finite projections. The
exceptional polynomial and number of sheets may depend on the projection. -/
def GenericProjectionSheets : Prop :=
  ∀ (U : Y.Opens), IsAffineOpen U → Nonempty U →
    ∀ (s : ℕ) (g : MvPolynomial (Fin s) ℂ →+* Γ(Y,U)),
      Function.Injective g → g.Finite →
      (∀ (c : ℂ) x, chartValue r U x (g (MvPolynomial.C c)) = c) →
      ∃ (D : MvPolynomial (Fin s) ℂ) (m : ℕ), D ≠ 0 ∧
        HasCoordinateSheets (projectedPoint (chartValue r U) g) (chartValue r U) D m

theorem trace_denominator_on_affine [LocallyOfFiniteType r] [AlgebraicGeometry.IsReduced Y]
    (hU : IsAffineOpen U) {s : ℕ} (g : MvPolynomial (Fin s) ℂ →+* Γ(Y,U))
    (hi : Function.Injective g) (hg : g.Finite)
    (hc : ∀ (c : ℂ) x, chartValue r U x (g (MvPolynomial.C c)) = c)
    {D : MvPolynomial (Fin s) ℂ} {m : ℕ} (hD : D ≠ 0)
    (hs : HasCoordinateSheets (projectedPoint (chartValue r U) g) (chartValue r U) D m) :
    let v := chartValue r U
    ∃ d : Γ(Y,U), d ≠ 0 ∧ ∀ z : domain r (𝟙 complexSpec) U → ℂ,
      z ∈ analyticRing (domain r (𝟙 complexSpec) U) →
      HasPowerGrowth (fun x => projectionHeight (projectedPoint v g x)) z →
        ∃ a : Γ(Y,U), ∀ x, v x a = v x d * z x := by
  let v := chartValue r U
  have hx : ∃ x, v x (g D) ≠ 0 := by
    by_contra hn
    apply hD
    apply hi
    rw [map_zero]
    apply affine_zero_of_complex_values r hU
    intro x h
    by_contra he
    exact hn ⟨⟨x, h⟩, he⟩
  have hsep : ∀ x y, x ≠ y → ∃ a, v x a ≠ v y a := by
    intro x y h
    by_contra hn
    apply h
    apply Subtype.ext
    apply affine_point_ext hU x.property y.property
    intro a
    by_contra ha
    exact hn ⟨a, ha⟩
  exact common_trace_denominator (projectedPoint v g) v g (eval_projectedPoint v g hc)
    (hasLocalSheets_of_coordinates r hU _ hs) hx (fun c => ⟨g (MvPolynomial.C c), hc c⟩)
    hsep (analytic_regular r (𝟙 complexSpec) U) (regular_growth_of_finite_projection v g hg hc)

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)]

theorem algebraizesPoles_of_generic_sheets (hp : IsProjectiveMorphism p)
    (hs : GenericProjectionSheets (complexProjection p)) :
    letI := smoothSurfaceAtlas p eqd hd
    AlgebraizesPoles (holomorphicMap p eqd hd) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := complex_projection_smooth p
  letI : AlgebraicGeometry.IsReduced (complexScheme p) := SurfaceRR.reduced (complexProjection p)
  refine fun U hU z hz => ?_
  by_cases hu : Nonempty U
  · letI : Nonempty U := hu
    obtain ⟨s, g, hi, hg, hc, H⟩ := exists_projection_with_growth p eqd hd hp hU
    obtain ⟨D, m, hD, h⟩ := hs U hU hu s g hi hg hc
    obtain ⟨d, hne, hden⟩ :=
      trace_denominator_on_affine (complexProjection p) hU g hi hg hc hD h
    apply regular_of_common_denominator p eqd hd hU z
    refine ⟨d, hne, fun n => ?_⟩
    let S := analyticRing (domain (complexProjection p) (𝟙 complexSpec) U)
    have hza : z.val ∈ S :=
      (analytic_iff_holomorphic (smoothSurfaceAtlas_chart p eqd hd) z.val).mpr z.property
    obtain ⟨a, ha⟩ := hden (fun x => z.val x ^ n) (S.pow_mem hza n)
      (power_growth_pow (H z hz) n)
    refine ⟨a, ?_⟩
    apply Subtype.ext
    funext x
    exact ha x
  · refine ⟨0, ?_⟩
    apply Subtype.ext
    funext x
    exact (hu ⟨⟨center x.val, x.property⟩⟩).elim

theorem forms_zero_of_generic_sheets (hp : IsProjectiveMorphism p)
    (hs : GenericProjectionSheets (complexProjection p)) :
    Function.Bijective (covectorComparisonMap p eqd hd 0) ∧
    Function.Bijective (volumeComparisonMap p eqd hd 0) :=
  forms_zero_of_algebraizesPoles p eqd hd (algebraizesPoles_of_generic_sheets p eqd hd hp hs)

end QHD.StacksBridge.Analytification
