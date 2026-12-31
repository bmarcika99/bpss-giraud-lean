import QHD.StacksBridge.AnalyticCohomologyMaps
import QHD.StacksBridge.HolomorphicCoordinateBasis

/-! # Local frames from regular functions on the complex scheme

Shrink the two regular parameters defining a chart to a common Zariski
open. Their algebraic differentials and their exterior product give
bases after applying the comparison maps and allowing holomorphic
coefficients on a sufficiently small analytic neighbourhood.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace IsManifold Filter
open scoped Topology Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

section Coordinates

variable {Y S : Scheme.{0}} {r : Y ⟶ S} {c : complexSpec ⟶ S}
  [ChartedSpace CPlane (Point r c)]

theorem regular_chart_coordinates (x : Point r c) (hc : IsSurfaceChart (surfaceChart x)) :
    ∃ (U : Y.Opens) (a b : Γ(Y,U)) (D : Opens (Point r c)), x ∈ D ∧
      ∃ k : D ≤ domain r c U, (∀ y ∈ D, y ∈ (surfaceChart x).source) ∧
        ∀ y : D, surfaceChart x y.val =
          (evaluate r c U a ⟨y.val, k y.property⟩, evaluate r c U b ⟨y.val, k y.property⟩) := by
  have hx := mem_chart_source CPlane x
  obtain ⟨u, v, huv⟩ := (hc x hx).1
  let U := u.1.val ⊓ v.1.val
  have hu : U ≤ u.1.val := inf_le_left
  have hv : U ≤ v.1.val := inf_le_right
  have hxU : x ∈ domain r c U := ⟨u.1.property, v.1.property⟩
  have he : ∀ᶠ y in 𝓝 x, y ∈ domain r c U ∧ y ∈ (surfaceChart x).source ∧
      surfaceChart x y = (readParameter u y, readParameter v y) := by
    filter_upwards [(domain r c U).isOpen.mem_nhds hxU,
      (surfaceChart x).open_source.mem_nhds hx, huv] with y hy hs he
    exact ⟨hy, hs, he⟩
  obtain ⟨D, hD, ho, hd⟩ := mem_nhds_iff.mp he
  let W : Opens (Point r c) := ⟨D, ho⟩
  have k : W ≤ domain r c U := fun _ h => (hD h).1
  refine ⟨U, Y.presheaf.map (homOfLE hu).op u.2, Y.presheaf.map (homOfLE hv).op v.2,
    W, hd, k, fun _ h => (hD h).2.1, ?_⟩
  intro y
  have hy : center y.val ∈ U := k y.property
  refine (hD y.property).2.2.trans (Prod.ext ?_ ?_)
  · exact (readParameter_eq u y.val (hu hy)).trans (value_res y.val.hom hy hu u.2).symm
  · exact (readParameter_eq v y.val (hv hy)).trans (value_res y.val.hom hy hv v.2).symm

end Coordinates

section Maps

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  [IsManifold 𝓘(ℂ, CPlane) ∞ V]
  (r : Y ⟶ Spec (.of ℂ)) (f : holoSpace V ⟶ Y.toRingedSpace) (h : OverComplex r f)

/-- The three sections used here are the images of two algebraic
differentials and their algebraic wedge. -/
def regularFrameOn (U : Y.Opens) (a b : Γ(Y,U)) {D : Opens V} (k : D ≤ holoOpen f U) : Prop :=
  IsFormBasis (D := D)
    (restrictForm covectorLaw k ((cotangentMorphism r f h).val.app (op U)
      (r.universalRelativeDerivation.d (X := op U) a)))
    (restrictForm covectorLaw k ((cotangentMorphism r f h).val.app (op U)
      (r.universalRelativeDerivation.d (X := op U) b)))
    (restrictForm volumeLaw k ((volumeMorphism r f h).val.app (op U)
      (squareSection r.relativeDifferentials U
        ![r.universalRelativeDerivation.d (X := op U) a,
          r.universalRelativeDerivation.d (X := op U) b])))

theorem regularFrameOn_of_chart {i : V} (U : Y.Opens) (a b : Γ(Y,U)) {D : Opens V}
    (k : D ≤ holoOpen f U) (hi : ∀ y ∈ D, y ∈ (surfaceChart i).source)
    (hc : ∀ y : D, surfaceChart i y.val =
      ((holomorphicValue f U a).val ⟨y.val, k y.property⟩,
       (holomorphicValue f U b).val ⟨y.val, k y.property⟩)) :
    regularFrameOn r f h U a b k := by
  unfold regularFrameOn
  rw [volumeMorphism_d, cotangentMorphism_d, cotangentMorphism_d]
  exact restricted_coordinate_basis k hi (holomorphicValue f U a) (holomorphicValue f U b) hc

end Maps

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

/-- The same pair of regular functions works on every analytic subopen
of the neighbourhood, with unique holomorphic coefficients. -/
theorem analytic_local_frames (x : Point (complexProjection p) (𝟙 complexSpec)) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    ∃ (U : (complexScheme p).Opens) (a b : Γ(complexScheme p,U))
      (D : Opens (complexManifoldSpace p)), x ∈ D ∧
        ∃ k : D ≤ holoOpen (holomorphicMap p eqd hd) U,
          ∀ (W : Opens (complexManifoldSpace p)) (j : W ≤ D),
            regularFrameOn (complexProjection p) (holomorphicMap p eqd hd)
              (holomorphicMap_over p eqd hd) U a b (j.trans k) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  obtain ⟨U, a, b, D, hx, k, hi, hc⟩ :=
    regular_chart_coordinates x (smoothSurfaceAtlas_chart p eqd hd x)
  refine ⟨U, a, b, D, hx, k, ?_⟩
  intro W j
  exact regularFrameOn_of_chart (complexProjection p) (holomorphicMap p eqd hd)
    (holomorphicMap_over p eqd hd) (i := x) U a b (j.trans k)
    (fun y hy => hi y (j hy)) (fun y => hc ⟨y.val, j y.property⟩)

end QHD.StacksBridge.Analytification
