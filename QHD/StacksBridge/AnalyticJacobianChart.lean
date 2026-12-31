import QHD.StacksBridge.AnalyticImplicitGraph
import QHD.StacksBridge.AnalyticSurfaceCharts

/-! # Surface charts on the complex points from local defining equations

The equations need only cut out the affine zero locus near the chosen
point. Their differentials together with two coordinate projections
must give an isomorphism at that point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped Topology ContDiff Manifold

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

variable {X S : Scheme.{0}} [IsAffine S] {p : X ⟶ S} {b : complexSpec ⟶ S}
  {U : X.Opens} {ι J : Type} [Fintype ι]

def projectPair (i j : ι) (z : ι → ℂ) : CPlane := (z i, z j)

theorem projectPair_smooth (i j : ι) : ContDiff ℂ ω (projectPair i j) :=
  (contDiff_apply ℂ (fun _ : ι => ℂ) i).prodMk (contDiff_apply ℂ (fun _ : ι => ℂ) j)

theorem surfaceChart_of_graph (x : domain p b U) (hU : IsAffineOpen U)
    (a : ι → Γ(X,U)) (onto : Function.Surjective (presentation p a)) (i j : ι)
    (W : Set (ι → ℂ)) (T : Set CPlane) (g : CPlane → ι → ℂ)
    (oW : IsOpen W) (hx : coordinates p b a x ∈ W) (oT : IsOpen T)
    (left : ∀ z ∈ solutions p b a, z ∈ W →
      projectPair i j z ∈ T ∧ g (projectPair i j z) = z)
    (right : ∀ t ∈ T, g t ∈ solutions p b a ∧ g t ∈ W ∧
      projectPair i j (g t) = t ∧ ContDiffAt ℂ ∞ g t) :
    ∃ e : OpenPartialHomeomorph (Point p b) CPlane, x.val ∈ e.source ∧ IsSurfaceChart e := by
  classical
  let c := coordinates p b a
  let A := affineChart p b a hU onto
  let D := (Subtype.val : domain p b U → Point p b) '' (c ⁻¹' W)
  let v := localCoordinates (x := x.val) (U := U) x.property a
  let π := projectPair i j
  let k := fun t : CPlane => if h : g t ∈ solutions p b a then A.symm ⟨g t, h⟩ else x
  have kv (t : CPlane) (ht : t ∈ T) : c (k t) = g t := by
    unfold k
    rw [dif_pos (right t ht).1]
    exact congrArg Subtype.val (A.apply_symm_apply ⟨g t, (right t ht).1⟩)
  have hc : ContinuousOn k T := by
    have hg : ContinuousOn g T :=
      fun t ht => (right t ht).2.2.2.continuousAt.continuousWithinAt
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_of_coordinates p b a hU onto
    exact hg.domRestrict.congr fun t => (kv t.val t.property).symm
  have mem (y : Point p b) (hy : y ∈ D) : center y ∈ U := by
    obtain ⟨u, _, rfl⟩ := hy
    exact u.property
  have vc (y : domain p b U) : v y.val = c y :=
    localCoordinates_eq (x := x.val) (U := U) x.property a y.val y.property
  have fwd (y : Point p b) (hy : y ∈ D) : π (v y) ∈ T ∧ (k (π (v y))).val = y := by
    obtain ⟨u, hu, rfl⟩ := hy
    rw [vc]
    obtain ⟨ht, he⟩ := left (c u) (coordinates_solve p b a u) hu
    have eq : k (π (c u)) = u :=
      coordinates_injective p b a hU onto ((kv _ ht).trans he)
    exact ⟨ht, congrArg Subtype.val eq⟩
  have back (t : CPlane) (ht : t ∈ T) : (k t).val ∈ D ∧ π (v (k t).val) = t := by
    refine ⟨⟨k t, ?_, rfl⟩, ?_⟩
    · change c (k t) ∈ W
      rw [kv t ht]
      exact (right t ht).2.1
    · rw [vc, kv t ht]
      exact (right t ht).2.2.1
  have hv : ContinuousOn v D := by
    intro y hy
    have h : ContinuousAt (localCoordinates (mem y hy) a) y :=
      readTuple_continuous (x := y) (fun l => ⟨⟨U, mem y hy⟩, a l⟩)
    exact h.continuousWithinAt
  let e : OpenPartialHomeomorph (Point p b) CPlane :=
    { toFun := π ∘ v
      invFun := fun t => (k t).val
      source := D
      target := T
      map_source' := by intro y hy; exact (fwd y hy).1
      map_target' := by intro t ht; exact (back t ht).1
      left_inv' := by intro y hy; exact (fwd y hy).2
      right_inv' := by intro t ht; exact (back t ht).2
      open_source := (domain p b U).isOpen.isOpenMap_subtypeVal _
        (oW.preimage (coordinates_continuous p b a))
      open_target := oT
      continuousOn_toFun := (projectPair_smooth i j).continuous.comp_continuousOn hv
      continuousOn_invFun := continuous_subtypeVal.comp_continuousOn hc }
  refine ⟨e, ⟨x, hx, rfl⟩, ?_⟩
  refine surfaceChart_of_projection (e := e) hU a onto i j mem ?_ ?_
  · intro y hy
    change π (v y) = _
    have eq : v y = coordinates p b a ⟨y, mem y hy⟩ := vc ⟨y, mem y hy⟩
    rw [eq] <;> rfl
  · intro y hy
    have ht : e y ∈ T := e.map_source hy
    apply (right _ ht).2.2.2.congr_of_eventuallyEq
    filter_upwards [oT.mem_nhds ht] with t h
    change v (k t).val = g t
    rw [vc, kv t h]

variable [Fintype J]

def equations (b : complexSpec ⟶ S) (P : J → MvPolynomial ι Γ(S,⊤)) (z : ι → ℂ) (k : J) :
    ℂ := polynomialValue b (P k) z

theorem equations_smooth (b : complexSpec ⟶ S) (P : J → MvPolynomial ι Γ(S,⊤)) :
    ContDiff ℂ ω (equations b P) :=
  contDiff_pi.mpr fun k => polynomialValue_smooth b (P k)

theorem surfaceChart_of_jacobian (x : domain p b U) (hU : IsAffineOpen U)
    (a : ι → Γ(X,U)) (onto : Function.Surjective (presentation p a)) (i j : ι)
    (P : J → MvPolynomial ι Γ(S,⊤))
    (eqs : ∀ᶠ z in 𝓝 (coordinates p b a x), z ∈ solutions p b a ↔ equations b P z = 0)
    (L : (ι → ℂ) ≃L[ℂ] (CPlane × (J → ℂ)))
    (jac : HasFDerivAt (fun z => (projectPair i j z, equations b P z))
      (L : (ι → ℂ) →L[ℂ] (CPlane × (J → ℂ))) (coordinates p b a x)) :
    ∃ e : OpenPartialHomeomorph (Point p b) CPlane, x.val ∈ e.source ∧ IsSurfaceChart e := by
  obtain ⟨W, T, g, oW, hx, oT, left, right⟩ :=
    implicit_graph (coordinates_solve p b a x) (projectPair i j) (equations b P)
      (projectPair_smooth i j) (equations_smooth b P) eqs L jac
  exact surfaceChart_of_graph x hU a onto i j W T g oW hx oT left right

end QHD.StacksBridge.Analytification
