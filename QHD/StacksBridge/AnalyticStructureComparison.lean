import QHD.StacksBridge.AnalyticSurfaceCharts
import QHD.StacksBridge.AnalyticStructureSheaf
import QHD.StacksBridge.HolomorphicStructure

/-! # Comparison of the analytic and holomorphic structure sheaves

The local input is a cover by surface charts. In each direction the
comparison acts by the identity on the underlying functions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open scoped Topology ContDiff Manifold

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 330000

variable {X S : Scheme.{0}} {p : X ⟶ S} {b : complexSpec ⟶ S}
  {D : Opens (Point p b)}

section Comparison

variable [ChartedSpace CPlane (Point p b)]
  (hc : ∀ i : Point p b, IsSurfaceChart (surfaceChart i))

include hc in
theorem analytic_iff_holomorphic (f : D → ℂ) :
    IsAnalyticSection f ↔ f ∈ holoRing D := by
  constructor
  · intro hf
    change f ∈ formModule functionLaw D
    intro i x hx hi
    obtain ⟨ι, fin, t, G, hG, eq⟩ := hf x hx
    letI : Fintype ι := fin
    let e := surfaceChart i
    have ht : ContDiffAt ℂ ∞ (readTuple t ∘ e.symm) (e x) :=
      contDiffAt_pi.mpr fun j => (hc i x hi).2 (t j)
    have hg : ContDiffAt ℂ ∞ G ((readTuple t ∘ e.symm) (e x)) := by
      rw [Function.comp_apply, e.left_inv hi]
      exact hG
    apply (hg.comp _ ht).congr_of_eventuallyEq
    filter_upwards [chartDomain_near hi hx, (inverse_tendsto hi).eventually eq] with z hz he
    have h : (surfaceChart i).symm z ∈ D := hz.2
    simp only [readForm, dif_pos h]
    exact he h
  · intro hf x hx
    change f ∈ formModule functionLaw D at hf
    have hi := mem_chart_source CPlane x
    obtain ⟨u, v, huv⟩ := (hc x x hi).1
    let a : Bool → Parameter x := fun k => if k then v else u
    let pair := fun z : Bool → ℂ => (z false, z true)
    have hp : ContDiffAt ℂ ∞ pair (readTuple a x) :=
      (contDiffAt_apply ℂ (fun _ : Bool => ℂ) false _).prodMk
        (contDiffAt_apply ℂ (fun _ : Bool => ℂ) true _)
    have hg : ContDiffAt ℂ ∞ (readForm functionLaw f x) (pair (readTuple a x)) := by
      have h := hf x x hx hi
      rw [huv.self_of_nhds] at h
      exact h
    refine ⟨Bool, inferInstance, a, readForm functionLaw f x ∘ pair, hg.comp _ hp, ?_⟩
    filter_upwards [huv, (surfaceChart x).open_source.mem_nhds hi] with y he hy
    intro h
    change f ⟨y, h⟩ = readForm functionLaw f x (readParameter u y, readParameter v y)
    rw [← he]
    exact (readForm_at functionLaw f hy h).symm

def analyticRingEquiv (D : Opens (Point p b)) : analyticRing D ≃+* holoRing D where
  toFun f := ⟨f.val, (analytic_iff_holomorphic hc f.val).mp f.property⟩
  invFun f := ⟨f.val, (analytic_iff_holomorphic hc f.val).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem analyticRingEquiv_regular (U : X.Opens) (s : Γ(X,U)) :
    (analyticRingEquiv hc (domain p b U) (regularToAnalytic p b U s)).val =
      evaluate p b U s := rfl

def analyticPresheafIso :
    analyticPresheaf p b ≅ holoStructurePresheaf (TopCat.of (Point p b)) :=
  NatIso.ofComponents (fun D =>
    { hom := CommRingCat.ofHom (analyticRingEquiv hc D.unop).toRingHom
      inv := CommRingCat.ofHom (analyticRingEquiv hc D.unop).symm.toRingHom
      hom_inv_id := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
      inv_hom_id := CommRingCat.hom_ext (RingHom.ext fun _ => rfl) })
    (by intro D W i; exact CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

def analyticStructureIso :
    analyticSheaf p b ≅ holoStructure (TopCat.of (Point p b)) :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (Point p b))
    CommRingCat.{0}).preimageIso (analyticPresheafIso hc)

end Comparison

/-- The comparison for the atlas constructed from local graph charts. -/
def surfaceStructureIso
    (cov : ∀ x : Point p b, ∃ e : OpenPartialHomeomorph (Point p b) CPlane,
      x ∈ e.source ∧ IsSurfaceChart e) :
    letI := surfaceAtlas cov
    analyticSheaf p b ≅ holoStructure (TopCat.of (Point p b)) := by
  letI := surfaceAtlas cov
  exact analyticStructureIso (surfaceAtlas_chart cov)

end QHD.StacksBridge.Analytification
