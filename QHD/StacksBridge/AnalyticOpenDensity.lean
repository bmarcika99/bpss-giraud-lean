import QHD.StacksBridge.AnalyticSectionInjectivity
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Connected.Clopen

/-! # Density of Zariski opens in the connected analytic surface

The closure of a Zariski open is analytically open. In a ball meeting
that open, take a regular function whose nonvanishing locus lies in
the open and contains a point of the ball. Any smaller open ball
missing the Zariski open would force this function to vanish identically.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Metric
open scoped Topology Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

/-- Apply the one-variable identity theorem on a complex line. -/
theorem zero_on_plane_ball {c x y : CPlane} {r : ℝ} {f : CPlane → ℂ}
    (hf : ContDiffOn ℂ ∞ f (ball c r)) (hx : x ∈ ball c r) (hy : y ∈ ball c r)
    (hz : f =ᶠ[𝓝 x] 0) : f y = 0 := by
  let L : ℂ → CPlane := fun t => t • (y - x) + x
  have hL : Differentiable ℂ L :=
    ((differentiable_id : Differentiable ℂ (id : ℂ → ℂ)).smul_const (y - x)).add
      (differentiable_const x)
  have h₀ : L 0 = x := by simp [L]
  have h₁ : L 1 = y := by simp [L]
  let W := L ⁻¹' ball c r
  have ho : IsOpen W := isOpen_ball.preimage hL.continuous
  have hw : Convex ℝ W := by
    let l : ℂ →ₗ[ℂ] CPlane := LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (y - x)
    exact ((convex_ball c r).translate_preimage_left x).linear_preimage (l.restrictScalars ℝ)
  have hF : DifferentiableOn ℂ (f ∘ L) W := by
    intro t ht
    have d := (hf.contDiffAt (isOpen_ball.mem_nhds (show L t ∈ ball c r from ht))).differentiableAt
      (by simp)
    exact (d.comp t (hL t)).differentiableWithinAt
  have hm : (0 : ℂ) ∈ W := show L 0 ∈ ball c r from h₀.symm ▸ hx
  have hn : (1 : ℂ) ∈ W := show L 1 ∈ ball c r from h₁.symm ▸ hy
  have hlim : Tendsto L (𝓝 0) (𝓝 x) := by
    have h := hL.continuous.tendsto 0
    rwa [h₀] at h
  have he : f ∘ L =ᶠ[𝓝 (0 : ℂ)] 0 := hlim.eventually hz
  have eq := (hF.analyticOnNhd ho).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hw.isPreconnected hm he hn
  change f (L 1) = 0 at eq
  rwa [h₁] at eq

section Density

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
    (f : holoSpace V ⟶ Y.toRingedSpace)
    (hv : ∀ (T : Y.Opens) (d : Γ(Y,T)) (x : holoOpen f T),
      x.val ∈ holoOpen f (Y.basicOpen d) ↔ (holomorphicValue f T d).val x ≠ 0)

include hv in
theorem analytic_closure_open (U : Y.Opens) :
    IsOpen (closure (holoOpen f U : Set V)) := by
  let Z : Set V := holoOpen f U
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  obtain ⟨T, hT, hxT, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show f.hom.base x ∈ (⊤ : Y.Opens) from trivial)
  have hx' : x ∈ holoOpen f T := hxT
  obtain ⟨r, B, _, hB, hBT, hb, hs⟩ := chart_ball hx'
  obtain ⟨z, hzB, hzU⟩ := _root_.mem_closure_iff.mp hx (B : Set V) B.isOpen hB
  obtain ⟨d, hd, hzd⟩ := hT.exists_basicOpen_le
    (⟨f.hom.base z, hzU⟩ : U) (hBT hzB)
  let a := holomorphicValue f T d
  have hne : a.val ⟨z, hBT hzB⟩ ≠ 0 := (hv T d ⟨z, hBT hzB⟩).mp hzd
  refine Filter.mem_of_superset (B.isOpen.mem_nhds hB) ?_
  intro y hy
  by_contra hn
  have hzero : readForm functionLaw a.val x =ᶠ[𝓝 (surfaceChart x y)] 0 := by
    have hi := (hs y hy).1
    have ht : Tendsto (surfaceChart x).symm (𝓝 (surfaceChart x y)) (𝓝 y) := by
      have h := ((surfaceChart x).symm.continuousOn.continuousAt
        ((surfaceChart x).open_target.mem_nhds ((surfaceChart x).map_source hi))).tendsto
      rwa [(surfaceChart x).left_inv hi] at h
    have hn' : y ∈ (closure Z)ᶜ := hn
    filter_upwards [chartDomain_near hi (hBT hy),
      ht.eventually (isClosed_closure.isOpen_compl.mem_nhds hn')] with t h₁ h₂
    have h : (surfaceChart x).symm t ∈ holoOpen f T := h₁.2
    have hval : a.val ⟨(surfaceChart x).symm t, h⟩ = 0 := by
      by_contra he
      exact h₂ (subset_closure (show (surfaceChart x).symm t ∈ Z from
        hd ((hv T d ⟨_, h⟩).mpr he)))
    simp only [readForm, dif_pos h, hval, map_zero, Pi.zero_apply]
  have hf := (readForm_smooth functionLaw
    (⟨a.val, a.property⟩ : formModule functionLaw (holoOpen f T)) x).mono hb
  have e := zero_on_plane_ball hf (hs y hy).2 (hs z hzB).2 hzero
  exact hne ((readForm_at functionLaw a.val (hs z hzB).1 (hBT hzB)).symm.trans e)

include hv in
theorem analytic_open_dense [PreconnectedSpace V] (U : Y.Opens)
    (h : (holoOpen f U : Set V).Nonempty) : Dense (holoOpen f U : Set V) := by
  have hc : IsClopen (closure (holoOpen f U : Set V)) :=
    ⟨isClosed_closure, analytic_closure_open f hv U⟩
  exact dense_iff_closure_eq.mpr (hc.eq_univ (h.mono subset_closure))

end Density

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)] {U : (complexScheme p).Opens}

/-- Cancellation in the holomorphic ring, even if the affine open has
not been proved analytically connected. -/
theorem regular_factor_cancel (d : Γ(complexScheme p,U)) (hne : d ≠ 0) :
    letI := smoothSurfaceAtlas p eqd hd
    let f := holomorphicMap p eqd hd
    ∀ a b : holoRing (holoOpen f U),
      holomorphicValue f U d * a = holomorphicValue f U d * b → a = b := by
  letI := smoothSurfaceAtlas p eqd hd
  let f := holomorphicMap p eqd hd
  let W := holoOpen f U
  have hv (T : (complexScheme p).Opens) (c : Γ(complexScheme p,T)) (x : holoOpen f T) :
      x.val ∈ holoOpen f ((complexScheme p).basicOpen c) ↔
        (holomorphicValue f T c).val x ≠ 0 :=
    value_basic x.val.hom (U := T) x.property c
  have hD : Dense (holoOpen f ((complexScheme p).basicOpen d) : Set (complexManifoldSpace p)) := by
    apply analytic_open_dense f hv
    by_contra hn
    apply hne
    apply holomorphicValue_injective p eqd hd U
    rw [map_zero]
    apply Subtype.ext
    funext x
    by_contra h
    exact hn ⟨x.val, (hv U d x).mpr h⟩
  have cont (z : holoRing W) : Continuous z.val :=
    analytic_continuous ((analytic_iff_holomorphic (smoothSurfaceAtlas_chart p eqd hd)
      z.val).mpr z.property)
  refine fun a b e => ?_
  apply Subtype.ext
  funext x
  by_contra hx
  have ho : IsOpen {y : W | a.val y ≠ b.val y} := isOpen_ne_fun (cont a) (cont b)
  obtain ⟨_, ⟨y, hy, rfl⟩, hyD⟩ := hD.inter_open_nonempty _
    (W.isOpen.isOpenMap_subtypeVal _ ho) ⟨x.val, x, hx, rfl⟩
  exact hy (mul_left_cancel₀ ((hv U d y).mp hyD)
    (congrArg (fun z : holoRing W => z.val y) e))

end QHD.StacksBridge.Analytification
