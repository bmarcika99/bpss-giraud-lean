import QHD.StacksBridge.ComplexPointTopology
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens

/-! # Complex points and scalar extension

Projection from the fibre product is a homeomorphism on complex points
over the chosen embedding. For continuity of the lift we use the affine
pushout, so the topology is independent of a projective embedding.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped Topology

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000

variable {X S : Scheme.{0}} (p : X ⟶ S) (b : complexSpec ⟶ S)

abbrev scalarPoints := Point (pullback.snd p b) (𝟙 complexSpec)

def liftPoint (x : Point p b) : scalarPoints p b where
  hom := pullback.lift x.hom (𝟙 complexSpec) (x.over.trans (Category.id_comp b).symm)
  over := pullback.lift_snd _ _ _

def projectPoint (x : scalarPoints p b) : Point p b where
  hom := x.hom ≫ pullback.fst p b
  over := by rw [Category.assoc, pullback.condition, ← Category.assoc, x.over, Category.id_comp]

theorem lift_fst (x : Point p b) : (liftPoint p b x).hom ≫ pullback.fst p b = x.hom :=
  pullback.lift_fst _ _ _

theorem project_lift (x : Point p b) : projectPoint p b (liftPoint p b x) = x :=
  point_ext (lift_fst p b x)

theorem lift_project (x : scalarPoints p b) : liftPoint p b (projectPoint p b x) = x := by
  apply point_ext
  apply pullback.hom_ext
  · exact lift_fst p b _
  · exact (liftPoint p b (projectPoint p b x)).over.trans x.over.symm

theorem projectPoint_continuous : Continuous (projectPoint p b) :=
  continuous_postcomp (pullback.fst p b) (projectPoint p b) (fun _ => rfl)

theorem center_lift (x : Point p b) :
    pullback.fst p b (center (liftPoint p b x)) = center x :=
  congrArg (fun t : complexSpec ⟶ X => t origin) (lift_fst p b x)

variable {U : X.Opens}

theorem lift_mem (x : Point p b) (h : center x ∈ U) :
    center (liftPoint p b x) ∈ (pullback.fst p b) ⁻¹ᵁ U := by
  change pullback.fst p b (center (liftPoint p b x)) ∈ U
  rw [center_lift]
  exact h

theorem lift_value (x : Point p b) (h : center x ∈ U) (s : Γ(X,U)) :
    value (liftPoint p b x).hom (lift_mem p b x h)
      ((pullback.fst p b).appLE U ((pullback.fst p b) ⁻¹ᵁ U) le_rfl s) =
      value x.hom h s := by
  rw [value_comp]
  have aux (t : complexSpec ⟶ X) (e : t = x.hom) (ht : t origin ∈ U) :
      value t ht s = value x.hom h s := by subst t; rfl
  exact aux _ (lift_fst p b x) _

variable [IsAffine S]

theorem liftPoint_affine (hU : IsAffineOpen U) :
    Continuous (fun z : domain p b U => liftPoint p b z.val) := by
  let W := (pullback.fst p b) ⁻¹ᵁ U
  have he : W = (pullback.fst p b) ⁻¹ᵁ U ⊓ (pullback.snd p b) ⁻¹ᵁ ⊤ := by
    rw [Scheme.Hom.preimage_top]
    exact (inf_eq_left.mpr le_top).symm
  have hW := IsAffineOpen.inf_preimage_of_isPullback (IsPullback.of_hasPullback p b)
    (isAffineOpen_top S) hU le_top (isAffineOpen_top complexSpec) le_top he
  have push := isPushout_appLE_of_isPullback (IsPullback.of_hasPullback p b)
    (isAffineOpen_top S) hU le_top (isAffineOpen_top complexSpec) le_top he
  let φ := fun z : domain p b U =>
    value (liftPoint p b z.val).hom (lift_mem p b (U := U) z.val z.property)
  let T : Subring Γ(pullback p b,W) :=
    { carrier := {r | Continuous fun z => φ z r}
      zero_mem' := by
        change Continuous (fun z => φ z 0)
        simp only [map_zero]
        exact continuous_const
      one_mem' := by
        change Continuous (fun z => φ z 1)
        simp only [map_one]
        exact continuous_const
      add_mem' := by
        intro a c ha hc
        change Continuous (fun z => φ z a) at ha
        change Continuous (fun z => φ z c) at hc
        change Continuous (fun z => φ z (a + c))
        simp only [map_add]
        exact Continuous.add ha hc
      mul_mem' := by
        intro a c ha hc
        change Continuous (fun z => φ z a) at ha
        change Continuous (fun z => φ z c) at hc
        change Continuous (fun z => φ z (a * c))
        simp only [map_mul]
        exact Continuous.mul ha hc
      neg_mem' := by
        intro a ha
        change Continuous (fun z => φ z a) at ha
        change Continuous (fun z => φ z (-a))
        simp only [map_neg]
        exact Continuous.neg ha }
  have top : ⊤ ≤ T := by
    rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout push]
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
    · have e : (fun z => φ z ((pullback.fst p b).appLE U W le_rfl a)) = evaluate p b U a :=
        funext fun z => lift_value p b (U := U) z.val z.property a
      change Continuous (fun z => φ z ((pullback.fst p b).appLE U W le_rfl a))
      rw [e]
      exact evaluate_continuous p b U a
    · have e : (fun z => φ z ((pullback.snd p b).appLE ⊤ W le_top c)) =
          fun _ : domain p b U => constants (𝟙 complexSpec) c :=
        funext fun z => value_base (liftPoint p b z.val) (lift_mem p b (U := U) z.val z.property) c
      change Continuous (fun z => φ z ((pullback.snd p b).appLE ⊤ W le_top c))
      rw [e]
      exact continuous_const
  refine continuous_in_affine hW (fun z : domain p b U => liftPoint p b z.val)
    (fun z => lift_mem p b (U := U) z.val z.property) ?_
  intro r
  exact top (show r ∈ (⊤ : Subring Γ(pullback p b,W)) from trivial)

theorem liftPoint_continuous : Continuous (liftPoint p b) := by
  refine continuous_of_cover_nhds
    (s := fun U : X.affineOpens => (domain p b U.val : Set (Point p b))) ?_ ?_
  · intro x
    obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (show center x ∈ (⊤ : X.Opens) from trivial)
    exact ⟨⟨U, hU⟩, (domain p b U).isOpen.mem_nhds hx⟩
  · intro U
    exact continuousOn_iff_continuous_domRestrict.mpr (liftPoint_affine p b U.property)

def baseChangeHomeomorph : Point p b ≃ₜ scalarPoints p b where
  toFun := liftPoint p b
  invFun := projectPoint p b
  left_inv := project_lift p b
  right_inv := lift_project p b
  continuous_toFun := liftPoint_continuous p b
  continuous_invFun := projectPoint_continuous p b

end QHD.StacksBridge.Analytification
