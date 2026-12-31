import QHD.StacksBridge.AnalyticAdaptedFrames
import QHD.StacksBridge.AnalyticBundleEmbedding
import QHD.StacksBridge.AnalyticPositiveShift

/-! # Exactness on bundles and the adjoints of the three form maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) {F G H : Y.Modules} {n t : ℕ}

theorem pulledBasis_natural (i : F ⟶ G) {U : Y.Opens} {B : Opens V}
    (s : Fin n → Γ(F,U)) (k : B ≤ holoOpen f U) (j : Fin n) :
    secMap ((_root_.pullback f).map i) B (pulledBasis f s k j) =
      pulledBasis f (fun a => i.app U (s a)) k j := by
  unfold pulledBasis
  rw [secMap_res, pullSection_natural]

theorem pullback_bundle_mono {i : F ⟶ G} {p : G ⟶ H} {w : i ≫ p = 0}
    (h : (ShortComplex.mk i p w).ShortExact) (hf : BundleRank F n) (hh : BundleRank H t) :
    CategoryTheory.Mono ((_root_.pullback f).map i) := by
  apply mono_of_secMap (V := V)
  apply secMap_injective_of_local
  intro x B hx
  obtain ⟨U,hu,s,u,hs,hm⟩ := exists_adapted_regularFrame h hf hh (f.hom.base x)
  let A := B ⊓ holoOpen f U
  have k : A ≤ holoOpen f U := inf_le_right
  refine ⟨A,inf_le_left,⟨hx,hu⟩,?_⟩
  let l := secMap ((_root_.pullback f).map i) A
  have e : pulledBasis f (Fin.append (fun j => i.app U (s j)) u) k =
      Fin.append (fun j => l (pulledBasis f s k j)) (pulledBasis f u k) := by
    have e' : (fun j => l (pulledBasis f s k j)) =
        pulledBasis f (fun j => i.app U (s j)) k :=
      funext fun j => pulledBasis_natural f i s k j
    rw [e']
    exact append_through (fun z : Γ(G,U) => secRes (pullModule f G) k (pullSection f U z))
      (fun j => i.app U (s j)) u
  have h' := (pulledBasis_bijective f hm k).1
  rw [e] at h'
  exact injective_of_initial_frame l (pulledBasis f s k) (pulledBasis f u k)
    (pulledBasis_surjective f hs k) h'

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
theorem pullback_additive : (_root_.pullback f).Additive := by
  letI : (_root_.pullback f).IsLeftAdjoint := (_root_.pullbackPushforwardAdjunction f).isLeftAdjoint
  letI : PreservesFiniteColimits (_root_.pullback f) := inferInstance
  exact Functor.additive_of_preservesBinaryBiproducts (_root_.pullback f)

/-- Keep the categorical exactness argument independent of the two presentations
of the category of modules on a scheme. -/
private theorem shortExact_leftAdjoint_of_mono {A B : Type*} [Category A] [Category B]
    [Abelian A] [Abelian B] {L : A ⥤ B} {P : B ⥤ A} (adj : L ⊣ P)
    (ha : L.Additive) (S : ShortComplex A) (hS : S.ShortExact)
    (hm : CategoryTheory.Mono (L.map S.f)) :
    ∃ w : L.map S.f ≫ L.map S.g = 0,
      (ShortComplex.mk (L.map S.f) (L.map S.g) w).ShortExact := by
  letI : L.Additive := ha
  letI : L.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive L
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : PreservesColimitsOfShape WalkingParallelPair L := inferInstance
  letI : Epi S.g := hS.epi_g
  have he : Epi (L.map S.g) := by
    constructor
    intro Z u v huv
    apply (adj.homEquiv S.X₃ Z).injective
    apply (cancel_epi S.g).mp
    exact (adj.homEquiv_naturality_left S.g u).symm.trans
      ((congrArg (adj.homEquiv S.X₂ Z) huv).trans (adj.homEquiv_naturality_left S.g v))
  have hs : (S.map L).ShortExact :=
    { mono_f := hm
      epi_g := he
      exact := hS.exact.map_of_epi_of_preservesCokernel L hS.epi_g
        (inferInstance : PreservesColimit (parallelPair S.f 0) L) }
  exact ⟨(S.map L).zero,hs⟩

attribute [local instance] Stacks.Cohomology.abelianModules in
theorem pullback_bundle_shortExact {i : F ⟶ G} {p : G ⟶ H} {w : i ≫ p = 0}
    (h : (ShortComplex.mk i p w).ShortExact) (hf : BundleRank F n) (hh : BundleRank H t) :
    ∃ hw : (_root_.pullback f).map i ≫ (_root_.pullback f).map p = 0,
      (ShortComplex.mk ((_root_.pullback f).map i) ((_root_.pullback f).map p) hw).ShortExact := by
  let S : ShortComplex (_root_.Modules Y.toRingedSpace) := ShortComplex.mk i p w
  have hS : S.ShortExact := h
  exact shortExact_leftAdjoint_of_mono
    (_root_.pullbackPushforwardAdjunction f) (pullback_additive f) S hS
    (pullback_bundle_mono f h hf hh)

def pullPair (F : Y.Modules) : ComparisonPair f :=
  ⟨F, pullModule f F, pullUnit f F⟩

theorem pullPair_framed (h : BundleRank F n) : FramedPair f (pullPair f F) :=
  ⟨n,h,pullUnit_frames f (F := F) (n := n)⟩

/-- The arrow used in the cohomology comparison is the unit followed
by the direct image of the analytic identification. -/
def Realized (X : ComparisonPair f) : Prop :=
  ∃ e : pullModule f X.lower ≅ X.upper,
    X.arrow = pullUnit f X.lower ≫ (_root_.pushforward f).map e.hom

theorem pullPair_realized (F : Y.Modules) : Realized f (pullPair f F) := by
  refine ⟨Iso.refl _, ?_⟩
  let u := (_root_.pullbackPushforwardAdjunction f).unit.app F
  exact (Category.comp_id u).symm.trans
    (congrArg (fun g => u ≫ g) ((_root_.pushforward f).map_id (pullModule f F)).symm)

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (φ : F ⟶ directForms f R)

abbrev formAdjoint : pullModule f F ⟶ holoModuleSheaf V R :=
  ((_root_.pullbackPushforwardAdjunction f).homEquiv F (holoModuleSheaf V R)).symm φ

theorem formAdjoint_basis {U : Y.Opens} {B : Opens V} (s : Fin n → Γ(F,U))
    (k : B ≤ holoOpen f U) (i : Fin n) :
    secMap (formAdjoint f φ) B (pulledBasis f s k i) =
      (show analyticSections (holoModuleSheaf V R) B from restrictedImage f φ k (s i)) := by
  refine (secMap_res (formAdjoint f φ) k (pullSection f U (s i))).trans ?_
  exact congrArg (secRes (holoModuleSheaf V R) k)
    (adjoint_section f (N := holoModuleSheaf V R) φ (s i))

theorem formAdjoint_iso (hf : BundleRank F n) (h : HasComparisonFrames f φ n) :
    IsIso (formAdjoint f φ) := by
  apply iso_of_local_secMap (V := V)
  intro x
  obtain ⟨U,hx,s,hs⟩ := exists_regularFrame F n hf (f.hom.base x)
  refine ⟨holoOpen f U,hx,?_⟩
  intro B k
  let l := secMap (formAdjoint f φ) B
  let a := frameMap ↥(holoRing B) (pulledBasis f s k)
  let b := frameMap ↥(holoRing B) (fun i => restrictedImage f φ k (s i))
  have ha : Function.Bijective a := pulledBasis_bijective f hs k
  have hb : Function.Bijective b := analyticFrame_bijective f φ h s hs k
  have eq (c : Fin n → holoRing B) : l (a c) = b c := by
    have e := frame_linear l (pulledBasis f s k) c
    have e' : (fun i => l (pulledBasis f s k i)) =
        fun i => (show analyticSections (holoModuleSheaf V R) B from restrictedImage f φ k (s i)) :=
      funext fun i => formAdjoint_basis f φ s k i
    rw [e'] at e
    exact e
  constructor
  · intro y z he
    obtain ⟨c,rfl⟩ := ha.2 y
    obtain ⟨d,rfl⟩ := ha.2 z
    exact congrArg a (hb.1 ((eq c).symm.trans (he.trans (eq d))))
  · intro y
    obtain ⟨c,hc⟩ := hb.2 y
    exact ⟨a c, (eq c).trans hc⟩

theorem formPair_realized (hf : BundleRank F n) (h : HasComparisonFrames f φ n) :
    Realized f (formPair f φ) := by
  refine ⟨@asIso _ _ _ _ (formAdjoint f φ) (formAdjoint_iso f φ hf h), ?_⟩
  have e := ((_root_.pullbackPushforwardAdjunction f).homEquiv F (holoModuleSheaf V R)).apply_symm_apply φ
  rw [Adjunction.homEquiv_unit] at e
  exact e.symm

end Forms

end QHD.StacksBridge.Analytification
