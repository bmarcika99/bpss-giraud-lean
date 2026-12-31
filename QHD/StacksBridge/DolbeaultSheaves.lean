import QHD.StacksBridge.DolbeaultSections
import QHD.StacksBridge.SoftResolution

/-! # Gluing smooth sections and defining the additive sheaf maps -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Filter IsManifold
open scoped Manifold ContDiff Topology

section Gluing

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] (R : SmoothLaw E)

theorem smooth_glue {ι : Type} (U : ι → Opens V) (a : ∀ i, smoothModule R (U i))
    (ha : ∀ i j, restrictSmooth R (inf_le_left : U i ⊓ U j ≤ U i) (a i) =
      restrictSmooth R (inf_le_right : U i ⊓ U j ≤ U j) (a j)) :
    ∃! b : smoothModule R (iSup U), ∀ i, restrictSmooth R (le_iSup U i) b = a i := by
  classical
  have cov (x : ↥(iSup U)) : ∃ i, x.val ∈ U i := Opens.mem_iSup.mp x.property
  choose j hj using cov
  let f : ↥(iSup U) → E := fun x => (a (j x)).val ⟨x.val, hj x⟩
  have hf (x : ↥(iSup U)) (i : ι) (h : x.val ∈ U i) :
      f x = (a i).val ⟨x.val, h⟩ := by
    exact congrArg (fun t : smoothModule R (U (j x) ⊓ U i) =>
      t.val ⟨x.val, hj x, h⟩) (ha (j x) i)
  have smooth : f ∈ smoothModule R (iSup U) := by
    intro k x hx hk
    let y : ↥(iSup U) := ⟨x, hx⟩
    have e := readSmooth_congr R (a (j y)).val f (le_iSup U (j y))
      (fun z hz => (hf ⟨z, le_iSup U (j y) hz⟩ (j y) hz).symm)
      hk (show x ∈ U (j y) from hj y)
    exact ((a (j y)).property k x (hj y) hk).congr_of_eventuallyEq e.symm
  refine ⟨⟨f, smooth⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hf ⟨x.val, le_iSup U i x.property⟩ i x.property
  · intro b hb
    apply Subtype.ext
    funext x
    exact congrArg (fun t : smoothModule R (U (j x)) => t.val ⟨x.val, hj x⟩) (hb (j x))

end Gluing

variable (V : TopCat.{0}) [ChartedSpace CPlane V]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [SMulCommClass ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

def smoothPresheaf (S : SmoothLaw E) : TopCat.Presheaf AddCommGrpCat.{0} V where
  obj U := AddCommGrpCat.of (smoothModule S U.unop)
  map i := AddCommGrpCat.ofHom (restrictSmooth S i.unop.le).toAddMonoidHom
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    rfl

def smoothSheaf (S : SmoothLaw E) : AbSheaf V :=
  ⟨smoothPresheaf V S, by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (smoothPresheaf V S)).mpr
    intro ι U a ha
    exact smooth_glue S U a ha⟩

abbrev underlyingForms (R : FormLaw E) : AbSheaf V :=
  (_root_.SheafOfModules.toSheaf _).obj (holoModuleSheaf V R)

variable [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] {R : FormLaw E}

def inclusion (hR : Regular R) (U : Opens V) :
    formModule R U →ₗ[ℂ] smoothModule (law0 hR) U where
  toFun a := ⟨a.val, fun i x hx hi => (a.property i x hx hi).restrict_scalars ℝ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def augment (hR : Regular R) : underlyingForms V R ⟶ smoothSheaf V (law0 hR) :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (inclusion V hR U.unop).toAddMonoidHom
     naturality := by
       intro U D i
       apply ConcreteCategory.hom_ext
       intro a
       rfl }⟩

theorem augment_mono (hR : Regular R) : Mono (augment V hR) := by
  constructor
  intro G b c e
  apply (sheafToPresheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0}).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  have he := ConcreteCategory.congr_hom (congrArg
    (fun f : G ⟶ smoothSheaf V (law0 hR) => f.hom.app U) e) a
  exact Subtype.ext (congrArg (fun t : smoothModule (law0 hR) U.unop => t.val) he)

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

def differential {S : SmoothLaw E} {T : SmoothLaw F} (d : SmoothOperator S T) :
    smoothSheaf V S ⟶ smoothSheaf V T :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (smoothDifferential d U.unop).toAddMonoidHom
     naturality := by
       intro U D i
       apply ConcreteCategory.hom_ext
       intro a
       exact smoothDifferential_restrict d i.unop.le a }⟩

theorem augment_d (hR : Regular R) : augment V hR ≫ differential V (firstOp hR) = 0 := by
  apply (sheafToPresheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0}).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  change smoothDifferential (firstOp hR) U.unop (inclusion V hR U.unop a) = 0
  apply Subtype.ext
  funext x
  have ha := (show formModule R U.unop from a).property x.val x.val x.property
    (mem_chart_source CPlane x.val)
  exact Prod.ext (bar_holomorphic axisX ha) (bar_holomorphic axisY ha)

theorem d_squared (hR : Regular R) :
    differential V (firstOp hR) ≫ differential V (lastOp hR) = 0 := by
  apply (sheafToPresheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0}).map_injective
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro a
  change smoothDifferential (lastOp hR) U.unop (smoothDifferential (firstOp hR) U.unop a) = 0
  let s : smoothModule (law0 hR) U.unop := a
  apply Subtype.ext
  funext x
  let i := x.val
  have hi := mem_chart_source CPlane i
  have e : readSmooth (law1 hR) (smoothDifferential (firstOp hR) U.unop s).val i
      =ᶠ[𝓝 (surfaceChart i i)] grad (readSmooth (law0 hR) s.val i) := by
    filter_upwards [chartDomain_near hi (show i ∈ U.unop from x.property)] with z hz
    have h := smoothDifferential_read (firstOp hR) s (i := i) (x := (surfaceChart i).symm z)
      ((surfaceChart i).map_target hz.1) hz.2
    rw [(surfaceChart i).right_inv hz.1] at h
    exact h
  exact ((lastOp hR).germ e).trans (curl_grad (s.property i i x.property hi))

end QHD.StacksBridge.HodgeComparison.Dolbeault
