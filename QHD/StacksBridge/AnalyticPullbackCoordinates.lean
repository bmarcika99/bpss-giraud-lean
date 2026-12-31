import QHD.StacksBridge.AnalyticOpenModule

/-! # Coordinates obtained from the pullback adjunction

A regular coordinate on U gives a map from the pullback to the
structure module on the inverse image of U. Its action on the
adjunction unit is evaluation of the regular coordinate.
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

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules}
  {U W T : Y.Opens} {n : ℕ} {s : Fin n → Γ(F,U)}

def regBasis (hs : IsRegularFrame F U s) (j : W ≤ U) :
    (Fin n → Γ(Y,W)) ≃ₗ[Γ(Y,W)] Γ(F,W) :=
  LinearEquiv.ofBijective (frameMap Γ(Y,W) (fun i => regularRes F j (s i))) (hs W j)

theorem regBasis_restrict (hs : IsRegularFrame F U s) (j : W ≤ U) (k : T ≤ W)
    (x : Γ(F,W)) :
    (regBasis hs (k.trans j)).symm (regularRes F k x) =
      fun i => Y.presheaf.map (homOfLE k).op ((regBasis hs j).symm x i) := by
  obtain ⟨c,rfl⟩ := (regBasis hs j).surjective x
  rw [LinearEquiv.symm_apply_apply]
  apply (regBasis hs (k.trans j)).injective
  rw [LinearEquiv.apply_symm_apply]
  change (OpenCech.res F k).hom (∑ i, c i • OpenCech.res F j (s i)) =
    ∑ i, Y.presheaf.map (homOfLE k).op (c i) • OpenCech.res F (k.trans j) (s i)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (F.map_smul (homOfLE k) (c i) (OpenCech.res F j (s i))).trans
    (congrArg (fun z : Γ(F,T) => Y.presheaf.map (homOfLE k).op (c i) • z)
      (OpenCech.res_res F k j (s i)))

abbrev pullModule (F : Y.Modules) : _root_.Modules (holoSpace V) :=
  (_root_.pullback f).obj F

abbrev pullUnit (F : Y.Modules) : F ⟶ directBundle f (pullModule f F) :=
  (_root_.pullbackPushforwardAdjunction f).unit.app F

abbrev pullSection (W : Y.Opens) :
    Γ(F,W) →ₛₗ[holomorphicValue f W] analyticSections (pullModule f F) (holoOpen f W) :=
  bundleImage f (M := pullModule f F) (pullUnit f F) W

theorem pullSection_res (j : W ≤ U) (x : Γ(F,U)) :
    secRes (pullModule f F) (holoIncl f j) (pullSection f U x) =
      pullSection f W (regularRes F j x) :=
  bundleCut_image f (M := pullModule f F) (pullUnit f F) j x

theorem pullSection_natural {G : Y.Modules} (g : F ⟶ G) (x : Γ(F,W)) :
    secMap ((_root_.pullback f).map g) (holoOpen f W) (pullSection f W x) =
      pullSection f W (g.app W x) :=
  congrArg (fun t : F ⟶ directBundle f (pullModule f G) => t.app W x)
    ((_root_.pullbackPushforwardAdjunction f).unit.naturality g).symm

theorem adjoint_section {N : _root_.Modules (holoSpace V)}
    (g : F ⟶ directBundle f N) (x : Γ(F,W)) :
    secMap (((_root_.pullbackPushforwardAdjunction f).homEquiv F N).symm g)
      (holoOpen f W) (pullSection f W x) = bundleImage f (M := N) g W x := by
  let a := _root_.pullbackPushforwardAdjunction f
  have e := (a.homEquiv F N).apply_symm_apply g
  rw [Adjunction.homEquiv_unit] at e
  exact congrArg (fun t : F ⟶ directBundle f N => t.app W x) e

theorem pullHom_ext {N : _root_.Modules (holoSpace V)} {a b : pullModule f F ⟶ N}
    (h : ∀ (W : Y.Opens) (x : Γ(F,W)),
      secMap a (holoOpen f W) (pullSection f W x) =
        secMap b (holoOpen f W) (pullSection f W x)) :
    a = b := by
  apply ((_root_.pullbackPushforwardAdjunction f).homEquiv F N).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply _root_.SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro B
  apply ModuleCat.hom_ext
  exact LinearMap.ext (h B.unop)

abbrev scalarModule (V : TopCat.{0}) [ChartedSpace CPlane V] :
    _root_.Modules (holoSpace V) :=
  _root_.SheafOfModules.unit (ringCatSheaf (holoSpace V))

def coordValue (hs : IsRegularFrame F U s) (i : Fin n) (W : Y.Opens) (x : Γ(F,W)) :
    holoRing (holoOpen f W ⊓ holoOpen f U) :=
  holomorphicValue f (W ⊓ U)
    ((regBasis hs (inf_le_right : W ⊓ U ≤ U)).symm (regularRes F inf_le_left x) i)

theorem coordValue_res (hs : IsRegularFrame F U s) (i : Fin n) (k : T ≤ W) (x : Γ(F,W)) :
    coordValue f hs i T (regularRes F k x) =
      restrictHolo (inf_le_inf (holoIncl f k) (le_refl (holoOpen f U)))
        (coordValue f hs i W x) := by
  let j : W ⊓ U ≤ U := inf_le_right
  let l := inf_le_inf k (le_refl U)
  have e : regularRes F (inf_le_left : T ⊓ U ≤ T) (regularRes F k x) =
      regularRes F l (regularRes F inf_le_left x) :=
    (OpenCech.res_res F inf_le_left k x).trans (OpenCech.res_res F l inf_le_left x).symm
  unfold coordValue
  rw [e, regBasis_restrict hs j l]
  exact holomorphicValue_res f l _

def regularCoordinate (hs : IsRegularFrame F U s) (i : Fin n) :
    F ⟶ directBundle f (meetModule (scalarModule V) (holoOpen f U)) where
  val :=
    { app B := by
        refine (ModuleCat.homEquiv (M := F.val.obj B)
          (N := (directBundle f (meetModule (scalarModule V) (holoOpen f U))).val.obj B)).symm
          { toFun := coordValue f hs i B.unop
            map_add' := ?_
            map_smul' := ?_ }
        · intro x y
          change coordValue f hs i B.unop (x + y) =
            coordValue f hs i B.unop x + coordValue f hs i B.unop y
          have e : regularRes F (inf_le_left : B.unop ⊓ U ≤ B.unop) (x + y) =
              regularRes F inf_le_left x + regularRes F inf_le_left y :=
            (OpenCech.res F (inf_le_left : B.unop ⊓ U ≤ B.unop)).hom.map_add x y
          unfold coordValue
          rw [e, map_add, Pi.add_apply, map_add]
          rfl
        · intro a x
          let W := B.unop
          let k : W ⊓ U ≤ W := inf_le_left
          have hOpen : holoOpen f (W ⊓ U) = holoOpen f W ⊓ holoOpen f U := by
            ext y
            rfl
          change coordValue f hs i W (a • x) =
            (hOpen ▸ restrictHolo (holoIncl f k) (holomorphicValue f W a)) *
              coordValue f hs i W x
          have e : regularRes F k (a • x) =
              Y.presheaf.map (homOfLE k).op a • regularRes F k x :=
            F.map_smul (homOfLE k) a x
          unfold coordValue
          rw [e, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, holomorphicValue_res]
          have hk : k = (inf_le_left : W ⊓ U ≤ W) := Subsingleton.elim _ _
          have hres : regularRes F k x =
              regularRes F (inf_le_left : W ⊓ U ≤ W) x :=
            congrArg (fun j : W ⊓ U ≤ W => regularRes F j x) hk
          rw [hres]
          rfl
      naturality := by
        intro B A k
        apply ModuleCat.hom_ext
        exact LinearMap.ext (coordValue_res f hs i k.unop.le) }

def pullCoordinate (hs : IsRegularFrame F U s) (i : Fin n) :
    pullModule f F ⟶ meetModule (scalarModule V) (holoOpen f U) :=
  ((_root_.pullbackPushforwardAdjunction f).homEquiv F _).symm (regularCoordinate f hs i)

theorem pullCoordinate_unit (hs : IsRegularFrame F U s) (i : Fin n)
    (W : Y.Opens) (x : Γ(F,W)) :
    (show holoRing (holoOpen f W ⊓ holoOpen f U) from
      secMap (pullCoordinate f hs i) (holoOpen f W) (pullSection f W x)) =
        coordValue f hs i W x :=
  adjoint_section f (N := meetModule (scalarModule V) (holoOpen f U))
    (regularCoordinate f hs i) x

theorem pullCoordinate_basis (hs : IsRegularFrame F U s) (i j : Fin n) :
    (show holoRing (holoOpen f U ⊓ holoOpen f U) from
      secMap (pullCoordinate f hs i) (holoOpen f U) (pullSection f U (s j))) =
        if i = j then 1 else 0 := by
  rw [pullCoordinate_unit]
  let k : U ⊓ U ≤ U := inf_le_right
  have e : (regBasis hs k).symm (regularRes F k (s j)) = Pi.single j 1 := by
    apply (regBasis hs k).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (frameMap_single Γ(Y,U ⊓ U) (fun l => regularRes F k (s l)) j).symm
  unfold coordValue
  rw [e]
  by_cases h : i = j
  · subst i
    simp
    rfl
  · rw [Pi.single_eq_of_ne h, map_zero, if_neg h]
    rfl

end QHD.StacksBridge.Analytification
