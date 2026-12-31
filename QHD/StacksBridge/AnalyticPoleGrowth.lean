import QHD.StacksBridge.AnalyticPoleOverlap
import QHD.StacksBridge.ProjectionHeight

/-! # From algebraic poles to power growth

Use any real function H ≥ 2 on an affine chart that dominates every
regular function by a power. Near each point of the compactification,
the functions on the overlap bounded by powers of H form a subring.
An exponent on the whole chart follows by compactness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Topology Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000

open Filter IsManifold

section Local

variable {V : TopCat.{0}} [ChartedSpace CPlane V] {D : Opens V}

def growthNear (x : V) (H : D → ℝ) (hH : ∀ t, 2 ≤ H t) :
    Subring ↥(holoRing D) where
  carrier := {g | ∃ n : ℕ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ D,
    ‖g.val ⟨y, hy⟩‖ ≤ H ⟨y, hy⟩ ^ n}
  zero_mem' := by
    refine ⟨0, Eventually.of_forall fun y hy => ?_⟩
    change ‖(0 : ℂ)‖ ≤ H ⟨y, hy⟩ ^ 0
    simp
  one_mem' := by
    refine ⟨0, Eventually.of_forall fun y hy => ?_⟩
    change ‖(1 : ℂ)‖ ≤ H ⟨y, hy⟩ ^ 0
    simp
  add_mem' := by
    rintro a b ⟨m, ha⟩ ⟨n, hb⟩
    refine ⟨max m n + 1, ?_⟩
    filter_upwards [ha, hb] with y h₁ h₂
    exact fun hy => power_bound_add (hH ⟨y, hy⟩) (h₁ hy) (h₂ hy)
  mul_mem' := by
    rintro a b ⟨m, ha⟩ ⟨n, hb⟩
    refine ⟨m + n, ?_⟩
    filter_upwards [ha, hb] with y h₁ h₂
    exact fun hy => power_bound_mul (h₁ hy) (h₂ hy)
  neg_mem' := by
    rintro a ⟨m, ha⟩
    refine ⟨m, ?_⟩
    filter_upwards [ha] with y h
    intro hy
    change ‖-a.val ⟨y, hy⟩‖ ≤ H ⟨y, hy⟩ ^ m
    rw [norm_neg]
    exact h hy

/-- Only the larger open has to contain the point. -/
theorem holo_mem_growthNear {B : Opens V} (j : D ≤ B) {x : V} (hx : x ∈ B)
    (H : D → ℝ) (hH : ∀ t, 2 ≤ H t) (b : holoRing B) :
    restrictHolo j b ∈ growthNear x H hH := by
  have hi := mem_chart_source CPlane x
  have ht : ContinuousAt (surfaceChart x) x :=
    (surfaceChart x).continuousOn.continuousAt ((surfaceChart x).open_source.mem_nhds hi)
  have hc : ContinuousAt (readForm functionLaw b.val x ∘ surfaceChart x) x :=
    (b.property x x hx hi).continuousAt.comp ht
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖(readForm functionLaw b.val x ∘ surfaceChart x) x‖
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  filter_upwards [(surfaceChart x).open_source.mem_nhds hi,
    hc.norm.eventually (gt_mem_nhds hn)] with y hy he
  intro h
  change ‖readForm functionLaw b.val x (surfaceChart x y)‖ < (2 : ℝ) ^ n at he
  rw [readForm_at functionLaw b.val hy (j h)] at he
  exact he.le.trans (pow_le_pow_left₀ (by norm_num) (hH ⟨y, h⟩) n)

theorem power_growth_of_compact [CompactSpace V] (H : D → ℝ)
    (hH : ∀ t, 2 ≤ H t) (z : D → ℂ)
    (h : ∀ x : V, ∃ n : ℕ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ D,
      ‖z ⟨y, hy⟩‖ ≤ H ⟨y, hy⟩ ^ n) : HasPowerGrowth H z := by
  classical
  choose n hn using h
  have nb (x : V) : ∃ W : Set V, IsOpen W ∧ x ∈ W ∧
      ∀ y ∈ W, ∀ hy : y ∈ D, ‖z ⟨y, hy⟩‖ ≤ H ⟨y, hy⟩ ^ n x := by
    obtain ⟨W, hw, ho, hx⟩ := mem_nhds_iff.mp (hn x)
    exact ⟨W, ho, hx, fun _ hy => hw hy⟩
  choose W ho hx hw using nb
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s.sup n, ?_⟩
  intro y
  obtain ⟨x, hxy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ y.val))
  obtain ⟨hxs, hy⟩ := Set.mem_iUnion.mp hxy
  have h₁ : 1 ≤ H y := le_trans (by norm_num : (1 : ℝ) ≤ 2) (hH y)
  exact (hw x y.val hy y.property).trans (pow_le_pow_right₀ h₁ (Finset.le_sup (f := n) hxs))

end Local

section Scheme

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) {U T W : Y.Opens}

theorem pole_power_growth [Y.IsSeparated] [CompactSpace V]
    (hn : ∀ (T : Y.Opens) (d : Γ(Y,T)) (x : holoOpen f T),
      (holomorphicValue f T d).val x ≠ 0 → x.val ∈ holoOpen f (Y.basicOpen d))
    (hU : IsAffineOpen U) (z : holoRing (holoOpen f U)) (hz : HasAlgebraicPoles f U z)
    (H : holoOpen f U → ℝ) (hH : ∀ t, 2 ≤ H t)
    (hreg : ∀ a, HasPowerGrowth H (holomorphicValue f U a).val) :
    HasPowerGrowth H z.val := by
  apply power_growth_of_compact H hH
  intro x
  obtain ⟨T, hT, hxT, hp⟩ := hz (f.hom.base x)
  have hx : x ∈ holoOpen f T := hxT
  let D := holoOpen f (U ⊓ T)
  let i : D ≤ holoOpen f U := holoIncl f (inf_le_left : U ⊓ T ≤ U)
  let j : D ≤ holoOpen f T := holoIncl f (inf_le_right : U ⊓ T ≤ T)
  let L : D → ℝ := fun t => H ⟨t.val, i t.property⟩
  have hl (t : D) : 2 ≤ L t := hH _
  let S := growthNear x L hl
  have hu (a : Γ(Y,U)) : restrictHolo i (holomorphicValue f U a) ∈ S := by
    obtain ⟨m, hm⟩ := hreg a
    exact ⟨m, Eventually.of_forall fun y hy => hm ⟨y, i hy⟩⟩
  have ht (b : holoRing (holoOpen f T)) : restrictHolo j b ∈ S :=
    holo_mem_growthNear j hx L hl b
  have h := pole_overlap_mem f hU hT (hn T) z hp S hu ht
  change ∃ n : ℕ, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ D,
    ‖(restrictHolo i z).val ⟨y, hy⟩‖ ≤ L ⟨y, hy⟩ ^ n at h
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  filter_upwards [h, (holoOpen f T).isOpen.mem_nhds hx] with y he hyt
  exact fun hy => he ⟨hy, hyt⟩

end Scheme

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
  (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))

theorem projective_pole_growth (hp : IsProjectiveMorphism p)
    {U : (complexScheme p).Opens} (hU : IsAffineOpen U) :
    letI := smoothSurfaceAtlas p eqd hd
    let f := holomorphicMap p eqd hd
    ∀ z : holoRing (holoOpen f U), HasAlgebraicPoles f U z →
      ∀ H : holoOpen f U → ℝ, (∀ t, 2 ≤ H t) →
        (∀ a, HasPowerGrowth H (holomorphicValue f U a).val) → HasPowerGrowth H z.val := by
  letI := smoothSurfaceAtlas p eqd hd
  letI : CompactSpace (complexManifoldSpace p) := (complexFibre_topology p hp).1
  letI : IsProper (complexProjection p) :=
    isProper_of_isProjectiveMorphism _ (complex_projection_projective p hp)
  letI : (complexScheme p).IsSeparated :=
    (isSeparated_iff_scheme_isSeparated (complexProjection p)).mp inferInstance
  let f := holomorphicMap p eqd hd
  have hn (T : (complexScheme p).Opens) (d : Γ(complexScheme p,T)) (x : holoOpen f T) :
      (holomorphicValue f T d).val x ≠ 0 → x.val ∈ holoOpen f ((complexScheme p).basicOpen d) :=
    (value_basic x.val.hom (U := T) x.property d).mpr
  exact pole_power_growth f hn hU

end QHD.StacksBridge.Analytification
