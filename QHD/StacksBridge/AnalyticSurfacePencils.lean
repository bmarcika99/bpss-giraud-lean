import QHD.StacksBridge.AnalyticPowerSections

/-! # Two pencils for the powers of a polarization of the complex surface -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.Cohomology.FormalFunctions (baseRingHom)
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 520000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf
attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section General

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
    (f : holoSpace V ⟶ Y.toRingedSpace) {L : Y.Modules} [IsInvertibleModule Y L]

def sectionSequence (s : Γ(L,⊤)) : SectionSequence (analyticPowers f L) :=
  fun n => (_root_.pullback f).map (sectionStep s n)

theorem sequence_commutes (h : HasUnitSections L) (a b : Γ(L,⊤)) :
    SectionCommutes (sectionSequence f a) (sectionSequence f b) := by
  intro n
  exact ((_root_.pullback f).map_comp (sectionStep a n) (sectionStep b (n+1))).symm.trans
    ((congrArg (_root_.pullback f).map (sectionStep_comm h a b n)).trans
      ((_root_.pullback f).map_comp (sectionStep b n) (sectionStep a (n+1))))

def sectionPencil (h : HasUnitSections L) (a b : Γ(L,⊤)) : TwistPencil (analyticPowers f L) :=
  ⟨sectionSequence f a,sectionSequence f b,sequence_commutes f h a b⟩

theorem sectionPencil_direction (r : Y ⟶ complexSpec) (hr : OverComplex r f)
    (h : HasUnitSections L) (a b : Γ(L,⊤)) (z : Option ℂ) :
    (sectionPencil f h a b).direction z = sectionSequence f (sectionDirection r a b z) := by
  cases z with
  | none => rfl
  | some t =>
    funext n
    apply pullHom_ext f (F := APow L n) (N := pullModule f (APow L (n+1)))
    intro W x
    let B := holoOpen f W
    let s := pullSection f W x
    have e : holomorphicValue f W (resO (le_top : W ≤ ⊤) (baseRingHom ℂ r t)) =
        algebraMap ℂ (↥(holoRing B)) t := by
      exact (holomorphicValue_res f (le_top : W ≤ ⊤) (baseRingHom ℂ r t)).trans
        (congrArg (restrictHolo (holoIncl f (le_top : W ≤ ⊤))) (hr t))
    change secMap ((_root_.pullback f).map (sectionStep b n)) B s -
        (algebraMap ℂ (↥(holoRing B)) t) •
          secMap ((_root_.pullback f).map (sectionStep a n)) B s =
      secMap ((_root_.pullback f).map (sectionStep (b - baseRingHom ℂ r t • a) n)) B s
    dsimp only [s,B]
    rw [pullSection_natural,pullSection_natural,pullSection_natural,sectionStep_sub,
      map_sub,map_smulₛₗ,e]

theorem power_bundle_rank (L : Y.Modules) [IsInvertibleModule Y L] (n : ℕ) :
    BundleRank (APow L n) 1 :=
  Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible
    (APow L n) (isInvertibleModule_tensorPowModule Y L _)

theorem sectionSequence_invertible (s : Γ(L,⊤)) (x : V)
    (hx : x ∈ holoOpen f (nvOpen L s)) : InvertibleSequenceAt (sectionSequence f s) x :=
  fun n => pullback_stalk_iso f (sectionStep s n) (power_bundle_rank L n)
    (sectionStep_bijective s n) hx

end General

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)]
    {L : (complexScheme p).Modules} [IsInvertibleModule (complexScheme p) L]

theorem sectionSequence_mono (s : Γ(L,⊤)) (hs : ∃ x, x ∈ nvOpen L s) (n : ℕ) :
    letI := smoothSurfaceAtlas p eqd hd
    CategoryTheory.Mono (sectionSequence (holomorphicMap p eqd hd) s n) := by
  letI := smoothSurfaceAtlas p eqd hd
  apply pulled_dense_mono (holomorphicMap p eqd hd) (sectionStep s n) (power_bundle_rank L n)
    (sectionStep_bijective s n) (dense_surface_open p eqd hd _ hs)
  intro B a
  exact analytic_continuous ((analytic_iff_holomorphic (smoothSurfaceAtlas_chart p eqd hd)
    a.val).mpr a.property)

theorem sectionSequence_finite (s t : Γ(L,⊤)) (h : (ZeroPair (complexProjection p) s t).Finite) :
    letI := smoothSurfaceAtlas p eqd hd
    FiniteCommonZeros (sectionSequence (holomorphicMap p eqd hd) s)
      (sectionSequence (holomorphicMap p eqd hd) t) := by
  letI := smoothSurfaceAtlas p eqd hd
  let f := holomorphicMap p eqd hd
  refine ⟨ZeroPair (complexProjection p) s t,h,?_⟩
  intro x hx
  by_cases hs : x ∈ holoOpen f (nvOpen L s)
  · exact Or.inl (sectionSequence_invertible f s x hs)
  · exact Or.inr (sectionSequence_invertible f t x (by
      by_contra ht
      exact hx ⟨hs,ht⟩))

theorem sectionCuts_of_triple (hp : IsProjectiveMorphism p) (a b c : Γ(L,⊤))
    (h : AffineTriple (nvOpen L a) (nvOpen L b) (nvOpen L c)) :
    letI := smoothSurfaceAtlas p eqd hd
    SectionCuts (analyticPowers (holomorphicMap p eqd hd) L) := by
  letI := smoothSurfaceAtlas p eqd hd
  let r := complexProjection p
  letI : IsProper r := isProper_of_isProjectiveMorphism _ (complex_projection_projective p hp)
  let f := holomorphicMap p eqd hd
  letI := integral_of_connected_analytic_surface p eqd hd
  have hr := holomorphicMap_over p eqd hd
  have cover : HasUnitSections L := by
    intro x
    rcases h.2.2.2.2.2.2 x with ha | hb | hc
    · exact ⟨a,ha⟩
    · exact ⟨b,hb⟩
    · exact ⟨c,hc⟩
  refine ⟨sectionPencil f cover a b,?_⟩
  intro z
  rw [sectionPencil_direction f r hr cover a b z]
  obtain ⟨hs,d,hdc⟩ := triple_directions r a b c h z
  let s := sectionDirection r a b z
  refine ⟨sectionSequence_mono p eqd hd s hs,sectionPencil f cover d c,
    sequence_commutes f cover s d,sequence_commutes f cover s c,?_⟩
  intro w
  rw [sectionPencil_direction f r hr cover d c w]
  exact sectionSequence_finite p eqd hd s _ (hdc w)

include eqd hd in
theorem surface_pencils (hp : IsProjectiveMorphism p) :
    ∃ (M : (complexScheme p).Modules) (hM : IsInvertibleModule (complexScheme p) M),
      letI := hM
      letI := smoothSurfaceAtlas p eqd hd
      Stacks.Ample.IsAmple (complexScheme p) M ∧
        SectionCuts (analyticPowers (holomorphicMap p eqd hd) M) := by
  obtain ⟨A,hA,_,n,_,hM,a,b,c,ht⟩ := complex_surface_sections p eqd hd hp
  letI : IsInvertibleModule (complexScheme p) A := hA
  let M := tensorPowModule (complexScheme p) A (n : ℤ)
  letI h : IsInvertibleModule (complexScheme p) M := isInvertibleModule_tensorPowModule _ A _
  exact ⟨M,h,hM,sectionCuts_of_triple p eqd hd hp a b c ht⟩

end QHD.StacksBridge.Analytification
