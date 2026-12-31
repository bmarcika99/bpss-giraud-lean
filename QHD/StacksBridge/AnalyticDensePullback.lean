import QHD.StacksBridge.AnalyticPencilComparison

/-! # A pullback bundle map invertible on a dense algebraic open -/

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

section Local

variable {V : TopCat.{0}} [ChartedSpace CPlane V] {M N : _root_.Modules (holoSpace V)}

theorem stalk_iso_of_local_bijection (g : M ⟶ N) {x : V} {D : Opens V} (hx : x ∈ D)
    (h : ∀ B : Opens V, B ≤ D → Function.Bijective (secMap g B)) :
    IsIso ((analyticStalk x).map g) := by
  let O := ringCatSheaf (holoSpace V)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (AlgebraicGeometry.SheafOfModules.stalkMap (X := V) O x g).hom
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_,?_⟩
  · intro a ha
    obtain ⟨U,hU,hu,t,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq M.val.presheaf a hx
    have e := AlgebraicGeometry.SheafOfModules.stalkMap_germ (X := V) O x g U hu t
    obtain ⟨W,hw,i,j,he⟩ := TopCat.Presheaf.germ_eq N.val.presheaf (U := U) (V := U)
      x hu hu (g.val.app (op U) t) 0
      (e.symm.trans (ha.trans (map_zero (TopCat.Presheaf.germ N.val.presheaf U x hu).hom).symm))
    have hz : secRes M i.le t = 0 := by
      apply (h W (i.le.trans hU)).1
      rw [secMap_res,map_zero]
      exact he.trans (map_zero (N.val.presheaf.map j.op).hom)
    have hg := TopCat.Presheaf.germ_res_apply M.val.presheaf i x hw t
    exact hg.symm.trans ((congrArg (TopCat.Presheaf.germ M.val.presheaf W x hw).hom hz).trans
      (map_zero (TopCat.Presheaf.germ M.val.presheaf W x hw).hom))
  · intro b
    obtain ⟨U,hU,hu,t,rfl⟩ := TopCat.Presheaf.exists_le_germ_eq N.val.presheaf b hx
    obtain ⟨a,rfl⟩ := (h U hU).2 t
    exact ⟨TopCat.Presheaf.germ M.val.presheaf U x hu a,
      AlgebraicGeometry.SheafOfModules.stalkMap_germ (X := V) O x g U hu a⟩

variable {Y : Scheme.{0}} (f : holoSpace V ⟶ Y.toRingedSpace) {F G : Y.Modules} {n : ℕ}

def BijectiveOver (i : F ⟶ G) (U : Y.Opens) : Prop :=
  ∀ W : Y.Opens, W ≤ U → Function.Bijective (i.app W)

theorem frame_onto_image (i : F ⟶ G) {U : Y.Opens} {s : Fin n → Γ(F,U)}
    (hs : IsRegularFrame F U s) (h : BijectiveOver i U) :
    IsRegularFrame G U (fun j => i.app U (s j)) := by
  intro W k
  have e : (fun j => regularRes G k (i.app U (s j))) =
      fun j => i.app W (regularRes F k (s j)) :=
    funext fun j => (OpenCech.app_res i k (s j)).symm
  rw [e]
  let a := fun j => regularRes F k (s j)
  have he : ⇑(frameMap Γ(Y,W) (fun j => i.app W (a j))) =
      (fun x => i.app W x) ∘ (frameMap Γ(Y,W) a) := by
    funext c
    exact (frame_linear ((OpenCech.ev Y W).map i).hom a c).symm
  rw [he]
  exact (h W k).comp (hs W k)

theorem pullback_on_frame (i : F ⟶ G) {U : Y.Opens} {s : Fin n → Γ(F,U)}
    (hs : IsRegularFrame F U s) (h : BijectiveOver i U)
    (B : Opens V) (k : B ≤ holoOpen f U) :
    Function.Bijective (secMap ((_root_.pullback f).map i) B) := by
  let l := secMap ((_root_.pullback f).map i) B
  have hx := pulledBasis_bijective f hs k
  have hy := pulledBasis_bijective f (frame_onto_image i hs h) k
  have e (c : Fin n → holoRing B) :
      l (frameMap ↥(holoRing B) (pulledBasis f s k) c) =
        frameMap ↥(holoRing B) (pulledBasis f (fun j => i.app U (s j)) k) c := by
    rw [frame_linear]
    exact congrArg (fun b => frameMap ↥(holoRing B) b c)
      (funext fun j => pulledBasis_natural f i s k j)
  change Function.Bijective l
  constructor
  · intro a b hab
    obtain ⟨c,rfl⟩ := hx.2 a
    obtain ⟨d,rfl⟩ := hx.2 b
    rw [e,e] at hab
    exact congrArg _ (hy.1 hab)
  · intro y
    obtain ⟨c,rfl⟩ := hy.2 y
    exact ⟨_,e c⟩

theorem pullback_stalk_iso (i : F ⟶ G) (hf : BundleRank F n) {U : Y.Opens}
    (h : BijectiveOver i U) {x : V} (hx : x ∈ holoOpen f U) :
    IsIso ((analyticStalk x).map ((_root_.pullback f).map i)) := by
  obtain ⟨W,hw,s,hs⟩ := exists_regularFrame F n hf (f.hom.base x)
  let T := W ⊓ U
  have ht : x ∈ holoOpen f T := ⟨hw,hx⟩
  apply stalk_iso_of_local_bijection _ ht
  exact pullback_on_frame f i (regularFrame_restrict F hs (inf_le_left : T ≤ W))
    (fun A k => h A (k.trans inf_le_right))

theorem dense_restriction (D : Opens V) (hd : Dense (D : Set V))
    (hc : ∀ U : Opens V, ∀ a : holoRing U, Continuous a.val)
    (B : Opens V) :
    Function.Injective (restrictHolo (inf_le_left : B ⊓ D ≤ B)) := by
  intro a b hab
  apply Subtype.ext
  funext x
  by_contra hn
  have ho : IsOpen {y : B | a.val y ≠ b.val y} := isOpen_ne_fun (hc B a) (hc B b)
  obtain ⟨_,⟨y,hy,rfl⟩,hy'⟩ := hd.inter_open_nonempty _
    (B.isOpen.isOpenMap_subtypeVal _ ho) ⟨x.val,x,hn,rfl⟩
  exact hy (congrArg (fun t : holoRing (B ⊓ D) => t.val ⟨y.val,y.property,hy'⟩) hab)

theorem pulled_dense_mono (i : F ⟶ G) (hf : BundleRank F n) {U : Y.Opens}
    (h : BijectiveOver i U) (hd : Dense (holoOpen f U : Set V))
    (hc : ∀ B : Opens V, ∀ a : holoRing B, Continuous a.val) :
    CategoryTheory.Mono ((_root_.pullback f).map i) := by
  let g := (_root_.pullback f).map i
  apply mono_of_secMap (V := V)
  apply secMap_injective_of_local
  intro x B hx
  obtain ⟨W,hw,s,hs⟩ := exists_regularFrame F n hf (f.hom.base x)
  let A := B ⊓ holoOpen f W
  let D := holoOpen f U
  have k : A ≤ holoOpen f W := inf_le_right
  have l : A ⊓ D ≤ A := inf_le_left
  have j : A ⊓ D ≤ holoOpen f (W ⊓ U) := fun _ h' => ⟨k h'.1,h'.2⟩
  have hi := (pullback_on_frame f i (regularFrame_restrict F hs (inf_le_left : W ⊓ U ≤ W))
    (fun T m => h T (m.trans inf_le_right)) _ j).1
  refine ⟨A,inf_le_left,⟨hx,hw⟩,?_⟩
  intro a b hab
  have hr : secRes (pullModule f F) l a = secRes (pullModule f F) l b := by
    apply hi
    rw [secMap_res,secMap_res,hab]
  obtain ⟨c,rfl⟩ := pulledBasis_surjective f hs k a
  obtain ⟨d,rfl⟩ := pulledBasis_surjective f hs k b
  rw [image_frameMap,image_frameMap] at hr
  have e : (fun t => secRes (pullModule f F) l (pulledBasis f s k t)) =
      pulledBasis f s (l.trans k) :=
    funext fun t => secRes_comp (pullModule f F) l k (pullSection f W (s t))
  rw [e] at hr
  have eq := (pulledBasis_bijective f hs (l.trans k)).1 hr
  have ecd : c = d := funext fun t => dense_restriction D hd hc A (congrFun eq t)
  exact congrArg _ ecd

end Local

open scoped Manifold ContDiff

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)]

theorem dense_surface_open (U : (complexScheme p).Opens) (hu : ∃ x, x ∈ U) :
    letI := smoothSurfaceAtlas p eqd hd
    Dense (holoOpen (holomorphicMap p eqd hd) U : Set (complexManifoldSpace p)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := integral_of_connected_analytic_surface p eqd hd
  let f := holomorphicMap p eqd hd
  have hv (T : (complexScheme p).Opens) (c : Γ(complexScheme p,T)) (x : holoOpen f T) :
      x.val ∈ holoOpen f ((complexScheme p).basicOpen c) ↔
        (holomorphicValue f T c).val x ≠ 0 :=
    value_basic x.val.hom (U := T) x.property c
  apply analytic_open_dense f hv
  obtain ⟨x,hx⟩ := hu
  letI : Nonempty U := ⟨⟨x,hx⟩⟩
  by_contra hn
  apply (one_ne_zero : (1 : Γ(complexScheme p,U)) ≠ 0)
  apply holomorphicValue_injective p eqd hd U
  apply Subtype.ext
  funext y
  exact (hn ⟨y.val,y.property⟩).elim

end QHD.StacksBridge.Analytification
