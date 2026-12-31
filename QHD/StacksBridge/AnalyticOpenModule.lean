import QHD.StacksBridge.AnalyticBundleFrames

/-! # Sections on the intersection with a fixed analytic open

The module on B with sections M(B ∩ D) realizes the direct image
of the restriction to D. It allows the global pullback adjunction
to be tested over a single trivializing open.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
  {M N : _root_.Modules (holoSpace V)} {A B D : Opens V}

abbrev analyticSections (M : _root_.Modules (holoSpace V)) (B : Opens V) :
    ModuleCat.{0} ↥(holoRing B) := M.val.obj (op B)

abbrev secRes (M : _root_.Modules (holoSpace V)) (j : A ≤ B) :
    analyticSections M B →ₛₗ[restrictHolo j] analyticSections M A :=
  M.val.restrictₛₗ (homOfLE j).op

abbrev secMap (g : M ⟶ N) (B : Opens V) :
    analyticSections M B →ₗ[↥(holoRing B)] analyticSections N B :=
  (g.val.app (op B)).hom

theorem secRes_comp (M : _root_.Modules (holoSpace V)) (i : A ≤ B) (j : B ≤ D)
    (x : analyticSections M D) :
    secRes M i (secRes M j x) = secRes M (i.trans j) x :=
  (M.val.map_comp_apply (homOfLE j).op (homOfLE i).op x).symm

theorem secRes_self (M : _root_.Modules (holoSpace V)) (x : analyticSections M B) :
    secRes M (le_refl B) x = x :=
  Stacks.SheafOfModules.res_id M x

theorem secMap_res (g : M ⟶ N) (i : A ≤ B) (x : analyticSections M B) :
    secMap g A (secRes M i x) = secRes N i (secMap g B x) :=
  PresheafOfModules.naturality_apply g.val (homOfLE i).op x

theorem secMap_ext {g h : M ⟶ N}
    (e : ∀ (B : Opens V) (x : analyticSections M B), secMap g B x = secMap h B x) :
    g = h := by
  apply _root_.SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro B
  apply ModuleCat.hom_ext
  exact LinearMap.ext (e B.unop)

theorem secMap_injective_of_local (g : M ⟶ N)
    (h : ∀ (x : V) (B : Opens V), x ∈ B → ∃ A : Opens V, A ≤ B ∧ x ∈ A ∧
      Function.Injective (secMap g A)) (B : Opens V) : Function.Injective (secMap g B) := by
  intro a b hab
  have hs : TopCat.Presheaf.IsSheaf (X := V) M.val.presheaf := M.isSheaf
  apply TopCat.Presheaf.IsSheaf.section_ext hs
  intro x hx
  obtain ⟨A,i,hxA,hi⟩ := h x B hx
  refine ⟨A,i,hxA,?_⟩
  change secRes M i a = secRes M i b
  apply hi
  rw [secMap_res, secMap_res, hab]

theorem mono_of_secMap (g : M ⟶ N)
    (h : ∀ B, Function.Injective (secMap g B)) : CategoryTheory.Mono g := by
  constructor
  intro P a b e
  apply secMap_ext
  intro B x
  apply h B
  exact congrArg (fun t : P ⟶ N => secMap t B x) e

theorem iso_of_local_secMap (g : M ⟶ N)
    (h : ∀ x : V, ∃ D : Opens V, x ∈ D ∧ ∀ B : Opens V, B ≤ D →
      Function.Bijective (secMap g B)) : IsIso g := by
  classical
  choose D hd bij using h
  have inj := secMap_injective_of_local g (fun x B hx =>
    ⟨B ⊓ D x,inf_le_left,⟨hx,hd x⟩,(bij x _ inf_le_right).1⟩)
  rw [← isIso_iff_of_reflects_iso _ (_root_.SheafOfModules.forget.{0}
      (ringCatSheaf (holoSpace V)) ⋙ PresheafOfModules.toPresheaf _),
    NatTrans.isIso_iff_isIso_app]
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let B : Opens V := U.unop
  change Function.Bijective (secMap g B)
  refine ⟨inj B, ?_⟩
  intro a
  let W (x : V) := B ⊓ D x
  have i (x : V) : W x ≤ B := inf_le_left
  choose b hb using fun x => (bij x (W x) inf_le_right).2 (secRes N (i x) a)
  have hc : B ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨x,hx,hd x⟩
  let S : TopCat.Sheaf AddCommGrpCat.{0} V := ⟨M.val.presheaf,M.isSheaf⟩
  have he : TopCat.Presheaf.IsCompatible S.obj W b := by
    intro x y
    let A := W x ⊓ W y
    have j : A ≤ W x := inf_le_left
    have k : A ≤ W y := inf_le_right
    change secRes M j (b x) = secRes M k (b y)
    apply inj A
    rw [secMap_res, secMap_res, hb, hb, secRes_comp, secRes_comp]
  obtain ⟨t,ht,_⟩ := S.existsUnique_gluing' W B (fun x => homOfLE (i x)) hc b he
  refine ⟨t, ?_⟩
  have hs : TopCat.Presheaf.IsSheaf (X := V) N.val.presheaf := N.isSheaf
  apply TopCat.Presheaf.IsSheaf.section_ext hs
  intro x hx
  refine ⟨W x,i x,⟨hx,hd x⟩,?_⟩
  have e : secRes M (i x) t = b x := ht x
  change secRes N (i x) (secMap g B t) = secRes N (i x) a
  rw [← secMap_res, e, hb]

def meetPresheaf (M : _root_.Modules (holoSpace V)) (D : Opens V) :
    TopCat.Presheaf AddCommGrpCat.{0} V where
  obj B := M.val.presheaf.obj (op (B.unop ⊓ D))
  map i := M.val.presheaf.map (homOfLE (inf_le_inf i.unop.le (le_refl D))).op
  map_id B := M.val.presheaf.map_id (op (B.unop ⊓ D))
  map_comp i j := M.val.presheaf.map_comp
    (homOfLE (inf_le_inf i.unop.le (le_refl D))).op
    (homOfLE (inf_le_inf j.unop.le (le_refl D))).op

theorem meetPresheaf_isSheaf (M : _root_.Modules (holoSpace V)) (D : Opens V) :
    (meetPresheaf M D).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (meetPresheaf M D)).mpr
  intro ι U a ha
  let W (i : ι) := U i ⊓ D
  let S : TopCat.Sheaf AddCommGrpCat.{0} V := ⟨M.val.presheaf,M.isSheaf⟩
  have hc : iSup U ⊓ D ≤ iSup W := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx.1
    exact Opens.mem_iSup.mpr ⟨i,hi,hx.2⟩
  have he : TopCat.Presheaf.IsCompatible S.obj W a := by
    intro i j
    have k : W i ⊓ W j ≤ (U i ⊓ U j) ⊓ D :=
      fun _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩
    have e : secRes M (inf_le_inf (inf_le_left : U i ⊓ U j ≤ U i) (le_refl D)) (a i) =
        secRes M (inf_le_inf (inf_le_right : U i ⊓ U j ≤ U j) (le_refl D)) (a j) := ha i j
    have e' := congrArg (secRes M k) e
    rw [secRes_comp, secRes_comp] at e'
    exact e'
  exact S.existsUnique_gluing' W (iSup U ⊓ D)
    (fun i => homOfLE (inf_le_inf (le_iSup U i) (le_refl D))) hc a he

def meetModule (M : _root_.Modules (holoSpace V)) (D : Opens V) :
    _root_.Modules (holoSpace V) := by
  let R := ringCatSheaf (holoSpace V)
  letI : ∀ B, Module (R.obj.obj B) ((meetPresheaf M D).obj B) :=
    fun B => Module.compHom (analyticSections M (B.unop ⊓ D))
      (restrictHolo (inf_le_left : B.unop ⊓ D ≤ B.unop))
  refine ⟨PresheafOfModules.ofPresheaf (R := R.obj) (meetPresheaf M D) ?_,
    meetPresheaf_isSheaf M D⟩
  intro B A i r x
  exact (secRes M (inf_le_inf i.unop.le (le_refl D))).map_smulₛₗ
    (restrictHolo (inf_le_left : B.unop ⊓ D ≤ B.unop) r) x

def meetHom (D : Opens V)
    (g : ∀ B : Opens V, analyticSections M B →ₛₗ[restrictHolo (inf_le_left : B ⊓ D ≤ B)]
      analyticSections N (B ⊓ D))
    (h : ∀ {A B : Opens V} (j : A ≤ B) (x : analyticSections M B),
      g A (secRes M j x) = secRes N (inf_le_inf j (le_refl D)) (g B x)) :
    M ⟶ meetModule N D where
  val :=
    { app B := (ModuleCat.homEquiv (M := M.val.obj B)
        (N := (meetModule N D).val.obj B)).symm
        { toFun := g B.unop
          map_add' := (g B.unop).map_add
          map_smul' := (g B.unop).map_smulₛₗ }
      naturality := by
        intro B A j
        apply ModuleCat.hom_ext
        exact LinearMap.ext (h j.unop.le) }

def meetRestriction (M : _root_.Modules (holoSpace V)) (D : Opens V) :
    M ⟶ meetModule M D :=
  meetHom (M := M) (N := M) D (fun B => secRes M inf_le_left)
    (by intro A B j x; rw [secRes_comp, secRes_comp])

end QHD.StacksBridge.Analytification
