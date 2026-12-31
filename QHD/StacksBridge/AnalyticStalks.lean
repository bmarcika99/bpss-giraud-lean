import QHD.StacksBridge.AnalyticStructureSheaf
import Mathlib.RingTheory.LocalRing.Basic

/-! # Local rings of analytic functions

The germ of a section is a unit exactly where its value is nonzero.
The inverse germ is represented by the reciprocal on the open set
where the section does not vanish.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 300000

variable {X S : Scheme.{0}} {p : X ⟶ S} {b : complexSpec ⟶ S} (x : Point p b)

def evalSection (D : Opens (Point p b)) (h : x ∈ D) : analyticRing D →+* ℂ where
  toFun f := f.val ⟨x, h⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def evaluationCocone : Cocone ((OpenNhds.inclusion x).op ⋙ analyticPresheaf p b) where
  pt := CommRingCat.of ℂ
  ι :=
    { app := fun U => CommRingCat.ofHom (evalSection x U.unop.val U.unop.property)
      naturality := by
        intro V W i
        exact CommRingCat.hom_ext (RingHom.ext fun _ => rfl) }

def stalkEval : (analyticPresheaf p b).stalk x →+* ℂ :=
  (colimit.desc _ (evaluationCocone x)).hom

theorem stalkEval_germ (D : Opens (Point p b)) (h : x ∈ D) (f : analyticRing D) :
    stalkEval x ((analyticPresheaf p b).germ D x h f) = f.val ⟨x, h⟩ := by
  dsimp [stalkEval, TopCat.Presheaf.germ]
  exact colimit.ι_desc_apply _ _ _

theorem stalkEval_surjective : Function.Surjective (stalkEval x) := by
  intro c
  let f : analyticRing (⊤ : Opens (Point p b)) := ⟨fun _ => c, analytic_constant _ c⟩
  exact ⟨(analyticPresheaf p b).germ ⊤ x trivial f, stalkEval_germ x ⊤ trivial f⟩

theorem inverse_near {D : Opens (Point p b)} (h : x ∈ D)
    (f : analyticRing D) (hn : f.val ⟨x, h⟩ ≠ 0) :
    ∃ (W : Opens (Point p b)) (_ : x ∈ W) (i : W ≤ D) (g : analyticRing W),
      analyticRestrict i f * g = 1 := by
  let A : Set D := {y | f.val y ≠ 0}
  have ho : IsOpen A := isOpen_ne.preimage (analytic_continuous f.property)
  let W : Opens (Point p b) := ⟨Subtype.val '' A, D.isOpen.isOpenMap_subtypeVal A ho⟩
  have i : W ≤ D := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  let u := analyticRestrict i f
  have hu : ∀ z, u.val z ≠ 0 := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact hy
  let g : analyticRing W := ⟨fun z => (u.val z)⁻¹, analytic_inverse u.property hu⟩
  refine ⟨W, ⟨⟨x, h⟩, hn, rfl⟩, i, g, Subtype.ext ?_⟩
  funext z
  exact mul_inv_cancel₀ (hu z)

theorem stalk_unit_iff (a : (analyticPresheaf p b).stalk x) :
    IsUnit a ↔ stalkEval x a ≠ 0 := by
  constructor
  · intro h
    exact isUnit_iff_ne_zero.mp (h.map (stalkEval x))
  · intro h
    let F := analyticPresheaf p b
    obtain ⟨U, hx, f, rfl⟩ := F.exists_germ_eq a
    have hn : (show analyticRing U from f).val ⟨x, hx⟩ ≠ 0 := by
      rw [← stalkEval_germ x U hx]
      exact h
    obtain ⟨W, hw, i, g, hg⟩ := inverse_near x hx f hn
    have e : F.germ W x hw (analyticRestrict i f) = F.germ U x hx f :=
      F.germ_res_apply (homOfLE i) x hw f
    apply isUnit_iff_exists_inv.mpr
    refine ⟨F.germ W x hw g, ?_⟩
    rw [← e]
    let j : analyticRing W →+* F.stalk x := (F.germ W x hw).hom
    change j (analyticRestrict i f) * j g = 1
    rw [← map_mul, hg, map_one]

theorem analytic_stalk_local : IsLocalRing ((analyticPresheaf p b).stalk x) := by
  letI : Nontrivial ((analyticPresheaf p b).stalk x) := (stalkEval_surjective x).nontrivial
  apply IsLocalRing.of_nonunits_add
  intro a c ha hc
  have eq (z : (analyticPresheaf p b).stalk x) :
      z ∈ nonunits ((analyticPresheaf p b).stalk x) ↔ stalkEval x z = 0 := by
    rw [mem_nonunits_iff, stalk_unit_iff]
    exact not_not
  apply (eq _).mpr
  rw [map_add, (eq a).mp ha, (eq c).mp hc, zero_add]

@[implicit_reducible]
def analyticSpace (p : X ⟶ S) (b : complexSpec ⟶ S) : LocallyRingedSpace.{0} where
  carrier := TopCat.of (Point p b)
  presheaf := analyticPresheaf p b
  IsSheaf := analytic_isSheaf p b
  isLocalRing y := analytic_stalk_local y

end QHD.StacksBridge.Analytification
