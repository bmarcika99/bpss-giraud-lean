import QHD.StacksBridge.AnalyticExpressions
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Tactic.Choose

/-! # The sheaf of analytic functions on the complex points -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open scoped Topology

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 280000

variable {X S : Scheme.{0}} {p : X ⟶ S} {b : complexSpec ⟶ S}

def analyticRing (D : Opens (Point p b)) : Subring (D → ℂ) where
  carrier := {f | IsAnalyticSection f}
  zero_mem' := analytic_constant D 0
  one_mem' := analytic_constant D 1
  add_mem' := by intro f g hf hg; exact analytic_add hf hg
  mul_mem' := by intro f g hf hg; exact analytic_mul hf hg
  neg_mem' := by intro f hf; exact analytic_neg hf

variable {D W : Opens (Point p b)}

def analyticRestrict (i : W ≤ D) : analyticRing D →+* analyticRing W where
  toFun f := ⟨fun y => f.val ⟨y.val, i y.property⟩, by
    intro x hx
    exact expression_congr ((show IsAnalyticSection f.val from f.property) x (i hx))
      (Eventually.of_forall fun _ h => ⟨i h, rfl⟩)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem analytic_gluing {ι : Type} (U : ι → Opens (Point p b))
    (a : ∀ i, analyticRing (U i))
    (h : ∀ i j, analyticRestrict (inf_le_left : U i ⊓ U j ≤ U i) (a i) =
      analyticRestrict (inf_le_right : U i ⊓ U j ≤ U j) (a j)) :
    ∃! f : analyticRing (iSup U), ∀ i, analyticRestrict (le_iSup U i) f = a i := by
  classical
  have cov (x : ↥(iSup U)) : ∃ i, x.val ∈ U i := Opens.mem_iSup.mp x.property
  choose j hj using cov
  let g : ↥(iSup U) → ℂ := fun x => (a (j x)).val ⟨x.val, hj x⟩
  have eq (x : ↥(iSup U)) (i : ι) (hi : x.val ∈ U i) :
      g x = (a i).val ⟨x.val, hi⟩ :=
    congrArg (fun t : analyticRing (U (j x) ⊓ U i) =>
      t.val ⟨x.val, hj x, hi⟩) (h (j x) i)
  have hg : IsAnalyticSection g := by
    intro x hx
    let i := j ⟨x, hx⟩
    have hi : x ∈ U i := hj ⟨x, hx⟩
    refine expression_congr ((show IsAnalyticSection (a i).val from (a i).property) x hi) ?_
    filter_upwards [(U i).isOpen.mem_nhds hi] with y hy
    intro k
    exact ⟨hy, eq ⟨y, k⟩ i hy⟩
  refine ⟨⟨g, hg⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact eq ⟨x.val, le_iSup U i x.property⟩ i x.property
  · intro f hf
    apply Subtype.ext
    funext x
    exact congrArg (fun t : analyticRing (U (j x)) => t.val ⟨x.val, hj x⟩) (hf (j x))

variable (p b)

def analyticPresheaf : TopCat.Presheaf CommRingCat.{0} (TopCat.of (Point p b)) where
  obj U := CommRingCat.of (↥(analyticRing U.unop))
  map i := CommRingCat.ofHom (analyticRestrict i.unop.le)
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)
  map_comp _ _ := CommRingCat.hom_ext (RingHom.ext fun _ => rfl)

theorem analytic_isSheaf : (analyticPresheaf p b).IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (analyticPresheaf p b)).mpr
  intro ι U a h
  exact analytic_gluing U a h

def analyticSheaf : TopCat.Sheaf CommRingCat.{0} (TopCat.of (Point p b)) :=
  ⟨analyticPresheaf p b, analytic_isSheaf p b⟩

/-- The pullback on regular functions is literal evaluation. -/
def regularToAnalytic (U : X.Opens) : Γ(X,U) →+* analyticRing (domain p b U) :=
  (evaluate p b U).codRestrict (analyticRing (domain p b U)) (analytic_regular p b U)

theorem regularToAnalytic_res {U V : X.Opens} (i : V ≤ U) (s : Γ(X,U)) :
    regularToAnalytic p b V (X.presheaf.map (homOfLE i).op s) =
      analyticRestrict (show domain p b V ≤ domain p b U from fun _ h => i h)
        (regularToAnalytic p b U s) := by
  apply Subtype.ext
  funext y
  exact value_res y.val.hom y.property i s

end QHD.StacksBridge.Analytification
