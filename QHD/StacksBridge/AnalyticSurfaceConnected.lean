import QHD.StacksBridge.AnalyticSurfaceDensity
import QHD.StacksBridge.AnalyticDegreeZero
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-! # Connectedness of the complex surface

On one affine open the characteristic function of a clopen set is
analytic and bounded. The trace denominator gives a regular section a
equal to d times this function. Thus a(a-d) vanishes. The two possible
values of a in the integral coordinate ring force the characteristic
function to be constant on the basic open of d. The density argument
uses surface charts and does not presuppose analytic connectedness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter
open scoped Topology

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 450000

/-- Use the normal decomposition already available for the analytic
descent argument. The coproduct argument is the one in StacksFrontier's
NormalConnectedIntegral, applied using compact opens. -/
theorem integral_of_geometrically_connected_smooth
    {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] [GeometricallyConnected p] : AlgebraicGeometry.IsIntegral X := by
  letI : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  letI : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton p
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have fin (U : X.Opens) (hc : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
    letI : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
    letI : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp hc
    letI : IsNoetherian U.toScheme := {}
    exact finite_irreducibleComponents_of_isNoetherian (X := U.toScheme)
  have hn := isNormal_of_isRegular _ (isRegular_of_smooth_over_field p)
  obtain ⟨ι,Y,_,hI,⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct fin).mp hn
  letI : ConnectedSpace (∐ Y : Scheme.{0}) :=
    e.hom.homeomorph.surjective.connectedSpace e.hom.homeomorph.continuous
  letI : ConnectedSpace (Σ i, Y i) :=
    (sigmaMk Y).symm.surjective.connectedSpace (sigmaMk Y).symm.continuous
  obtain ⟨i,t,_,ht⟩ := Sigma.isConnected_iff.mp (isConnected_univ (α := Σ i, Y i))
  have onto : Function.Surjective (Sigma.ι Y i) := by
    intro z
    obtain ⟨⟨j,y⟩,rfl⟩ := (sigmaMk Y).surjective z
    have hm : (⟨j,y⟩ : Σ i, Y i) ∈ Sigma.mk i '' t := ht ▸ Set.mem_univ _
    obtain ⟨y',_,hy'⟩ := hm
    cases hy'
    exact ⟨y', (sigmaMk_mk Y i y').symm⟩
  letI : Surjective (Sigma.ι Y i) := ⟨onto⟩
  letI : IsIso (Sigma.ι Y i) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,inferInstance⟩
  letI := hI i
  letI : AlgebraicGeometry.IsIntegral (∐ Y : Scheme.{0}) :=
    AlgebraicGeometry.IsIntegral.of_isIso (Sigma.ι Y i)
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv

section Affine

variable {Y : Scheme.{0}} (r : Y ⟶ complexSpec) [LocallyOfFiniteType r]
    [AlgebraicGeometry.IsIntegral Y] {U : Y.Opens} [Nonempty U]

include r in
private theorem basic_nonempty_of_ne_zero (hU : IsAffineOpen U)
    (d : Γ(Y,U)) (hd : d ≠ 0) : Nonempty ↥(Y.basicOpen d) := by
  by_contra hn
  apply hd
  apply affine_zero_of_complex_values r hU
  intro x hx
  by_contra hv
  exact hn ⟨⟨center x,(value_basic x.hom hx d).mpr hv⟩⟩

/-- A clopen set is constant on a nonempty Zariski open. -/
theorem clopen_constant_on_basic_open (hU : IsAffineOpen U)
    (S : Set (Point r (𝟙 complexSpec))) (hs : IsClopen S) :
    ∃ V : Y.Opens, Nonempty V ∧
      ((∀ x : Point r (𝟙 complexSpec), center x ∈ V → x ∉ S) ∨
       (∀ x : Point r (𝟙 complexSpec), center x ∈ V → x ∈ S)) := by
  classical
  let A := domain r (𝟙 complexSpec) U
  let z : A → ℂ := fun x => if x.val ∈ S then 1 else 0
  have hz : z ∈ analyticRing A := by
    change IsAnalyticSection z
    intro x hx
    by_cases h : x ∈ S
    · apply expression_congr (analytic_constant A 1 x hx)
      filter_upwards [hs.isOpen.mem_nhds h] with y hy
      exact fun k => ⟨k, if_pos hy⟩
    · apply expression_congr (analytic_constant A 0 x hx)
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds (show x ∈ Sᶜ from h)] with y hy
      exact fun k => ⟨k, if_neg (show y ∉ S from hy)⟩
  obtain ⟨s,g,hi,hg,hc⟩ := affine_finite_projection r U hU
  obtain ⟨D,m,hD,hsheets⟩ := generic_projection_sheets r U hU ‹Nonempty U› s g hi hg hc
  obtain ⟨d,hne,hden⟩ := trace_denominator_on_affine r hU g hi hg hc hD hsheets
  obtain ⟨a,ha⟩ := hden z hz (by
    refine ⟨0,fun x => ?_⟩
    by_cases h : x.val ∈ S <;> simp [z,h])
  have hm : a * (a - d) = 0 := by
    apply affine_zero_of_complex_values r hU
    intro x hx
    let t : A := ⟨x,hx⟩
    change chartValue r U t (a * (a - d)) = 0
    rw [map_mul,map_sub,ha t]
    by_cases h : x ∈ S <;> simp [z,t,h]
  refine ⟨Y.basicOpen d,basic_nonempty_of_ne_zero r hU d hne,?_⟩
  rcases mul_eq_zero.mp hm with h | h
  · left
    intro x hx hS
    have hw := Y.basicOpen_le d hx
    have hv := ha ⟨x,hw⟩
    apply (value_basic x.hom hw d).mp hx
    simpa [h,z,hS,chartValue] using hv.symm
  · right
    intro x hx
    by_contra hS
    have hw := Y.basicOpen_le d hx
    have hv := ha ⟨x,hw⟩
    apply (value_basic x.hom hw d).mp hx
    simpa [sub_eq_zero.mp h,z,hS,chartValue] using hv

/-- A clopen partition is detected on the basic open of its denominator. -/
theorem connected_points_of_charts [IsLocallyNoetherian Y] [SmoothOfRelativeDimension 2 r]
    (charts : ∀ x : Point r (𝟙 complexSpec),
      ∃ e : OpenPartialHomeomorph (Point r (𝟙 complexSpec)) CPlane,
        x ∈ e.source ∧ IsSurfaceChart e) :
    ConnectedSpace (Point r (𝟙 complexSpec)) := by
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint Y ∈ (⊤ : Y.Opens) from trivial)
  letI : Nonempty U := ⟨⟨genericPoint Y,hu⟩⟩
  have hn : Nonempty (Point r (𝟙 complexSpec)) := by
    by_contra h
    apply (one_ne_zero : (1 : Γ(Y,U)) ≠ 0)
    exact affine_zero_of_complex_values r hU 1 (fun x _ => (h ⟨x⟩).elim)
  refine connectedSpace_iff_clopen.mpr ⟨hn,?_⟩
  intro S hs
  obtain ⟨V,hV,h⟩ := clopen_constant_on_basic_open r hU S hs
  letI : Nonempty V := hV
  rcases h with h | h
  · left
    exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      obtain ⟨y,hy,hyV⟩ := surface_chart_meets_open r charts V S hs.isOpen ⟨x,hx⟩
      exact h y hyV hy
  · right
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_contra hx
    obtain ⟨y,hy,hyV⟩ :=
      surface_chart_meets_open r charts V Sᶜ hs.isClosed.isOpen_compl ⟨x,hx⟩
    exact hy (h y hyV)

end Affine

/-- The connectedness instance needed by the coherent comparison. -/
theorem complexManifold_connected {K : Type} [Field K] [Algebra K ℂ]
    {X : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p] [GeometricallyConnected p]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    ConnectedSpace (complexManifoldSpace p) := by
  let r := complexProjection p
  letI : Smooth r := complex_projection_smooth p
  letI : GeometricallyConnected r := by
    unfold r complexProjection
    infer_instance
  letI : AlgebraicGeometry.IsIntegral (complexScheme p) :=
    integral_of_geometrically_connected_smooth r
  letI : IsLocallyNoetherian (complexScheme p) := LocallyOfFiniteType.isLocallyNoetherian r
  letI := smoothOfRelativeDimension_of_equidimensional K p eqd 2 hd
  letI : SmoothOfRelativeDimension 2 r := complex_projection_relative_dimension p
  exact connected_points_of_charts r (smooth_surface_cover p eqd hd)

end QHD.StacksBridge.Analytification
