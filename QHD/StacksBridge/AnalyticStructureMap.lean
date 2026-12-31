import QHD.StacksBridge.AnalyticStalks

/-! # The canonical morphism of locally ringed spaces to the scheme -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 330000

variable {X S : Scheme.{0}} (p : X ⟶ S) (b : complexSpec ⟶ S)

def evaluationMorphism :
    (analyticSpace p b).toPresheafedSpace ⟶ X.toPresheafedSpace where
  base := TopCat.ofHom ⟨center, center_continuous p b⟩
  c :=
    { app := fun U => CommRingCat.ofHom (regularToAnalytic p b U.unop)
      naturality := by
        intro V W i
        exact CommRingCat.hom_ext (RingHom.ext (regularToAnalytic_res p b i.unop.le)) }

theorem evaluation_germ (x : Point p b) (U : X.Opens) (h : center x ∈ U) (s : Γ(X,U)) :
    (evaluationMorphism p b).stalkMap x (X.presheaf.germ U (center x) h s) =
      (analyticPresheaf p b).germ (domain p b U) x h (regularToAnalytic p b U s) :=
  ConcreteCategory.congr_hom (PresheafedSpace.stalkMap_germ (evaluationMorphism p b)
    U x h) s

theorem evaluation_germ_value (x : Point p b) (U : X.Opens) (h : center x ∈ U) (s : Γ(X,U)) :
    stalkEval x ((evaluationMorphism p b).stalkMap x (X.presheaf.germ U (center x) h s)) =
      value x.hom h s := by
  rw [evaluation_germ]
  exact stalkEval_germ x (domain p b U) h (regularToAnalytic p b U s)

/-- The unit test agrees with the principal Zariski open. -/
theorem evaluation_local (x : Point p b) : IsLocalHom ((evaluationMorphism p b).stalkMap x).hom := by
  constructor
  intro a ha
  obtain ⟨U, h, s, rfl⟩ := X.presheaf.exists_germ_eq (x := center x) a
  apply (X.mem_basicOpen s (center x) h).mp
  apply (value_basic x.hom h s).mpr
  rw [← evaluation_germ_value p b x U h s]
  exact (stalk_unit_iff x _).mp ha

def structureMap : analyticSpace p b ⟶ X.toLocallyRingedSpace where
  toHom := evaluationMorphism p b
  prop := evaluation_local p b

theorem structureMap_base (x : Point p b) : (structureMap p b).base x = center x := rfl

theorem structureMap_constants (U : X.Opens) (a : Γ(S,⊤)) :
    (regularToAnalytic p b U (p.appLE ⊤ U le_top a)).val =
      fun _ => constants b a :=
  funext fun x => value_base (U := U) x.val x.property a

end QHD.StacksBridge.Analytification
