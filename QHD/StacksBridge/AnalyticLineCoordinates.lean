import QHD.StacksBridge.AnalyticPullbackFrames
import QHD.StacksBridge.DolbeaultExact

/-! # Coordinates for a holomorphic line module on a surface

We use a possibly different generator around each point. The generators
live in the given sheaf and every coordinate change is a section of the
holomorphic structure sheaf on the full overlap.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
    {M : _root_.Modules (holoSpace V)} {A B D : Opens V}

structure LineCover (M : _root_.Modules (holoSpace V)) where
  dom : V → Opens V
  mem : ∀ i, i ∈ dom i
  gen : ∀ i, analyticSections M (dom i)
  basis : ∀ i (B : Opens V) (k : B ≤ dom i),
    Function.Bijective (fun c : holoRing B => c • secRes M k (gen i))

namespace LineCover

def functions (V : TopCat.{0}) [ChartedSpace CPlane V] :
    LineCover (holoModuleSheaf V functionLaw) where
  dom _ := ⊤
  mem _ := trivial
  gen _ := (1 : holoRing (⊤ : Opens V))
  basis i B k := by
    change Function.Bijective (fun c : holoRing B => c * 1)
    simp only [mul_one]
    exact Function.bijective_id

theorem of_pullback {Y : Scheme.{0}} (f : holoSpace V ⟶ Y.toRingedSpace)
    (L : Y.Modules) (hL : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} L 1) : Nonempty (LineCover (pullModule f L)) := by
  choose U hu hs₀ using fun x : V => exists_regularFrame L 1 hL (f.hom.base x)
  choose s hs using hs₀
  refine ⟨⟨fun i => holoOpen f (U i), hu, fun i => pullSection f (U i) (s i 0), ?_⟩⟩
  intro i W k
  let u := pulledBasis f (s i) k
  have he (c : Fin 1 → ↥(holoRing W)) : frameMap ↥(holoRing W) u c = c 0 • u 0 :=
    Fin.sum_univ_one (fun j => c j • u j)
  have hb := pulledBasis_bijective f (hs i) k
  change Function.Bijective (fun c : holoRing W => c • u 0)
  constructor
  · intro a b hab
    have e : (fun _ : Fin 1 => a) = fun _ => b :=
      hb.1 (by rw [he, he]; exact hab)
    exact congrFun e 0
  · intro t
    obtain ⟨c,hc⟩ := hb.2 t
    exact ⟨c 0, (he c).symm.trans hc⟩

variable (C : LineCover M) {i j : V}

def basisEquiv (k : B ≤ C.dom i) :
    ↥(holoRing B) ≃ₗ[↥(holoRing B)] analyticSections M B :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ↥(holoRing B) (analyticSections M B) (secRes M k (C.gen i)))
    (C.basis i B k)

def coord (i : V) (B : Opens V) :
    analyticSections M B →ₛₗ[restrictHolo (inf_le_left : B ⊓ C.dom i ≤ B)]
      ↥(holoRing (B ⊓ C.dom i)) :=
  (C.basisEquiv (i := i) inf_le_right).symm.toLinearMap.comp
    (secRes M (inf_le_left : B ⊓ C.dom i ≤ B))

theorem decompose (i : V) (s : analyticSections M B) :
    C.coord i B s • secRes M (inf_le_right : B ⊓ C.dom i ≤ C.dom i) (C.gen i) =
      secRes M (inf_le_left : B ⊓ C.dom i ≤ B) s :=
  (C.basisEquiv (i := i) (inf_le_right : B ⊓ C.dom i ≤ C.dom i)).apply_symm_apply _

theorem coord_res (i : V) (k : A ≤ B) (s : analyticSections M B) :
    C.coord i A (secRes M k s) =
      restrictHolo (inf_le_inf k (le_refl (C.dom i))) (C.coord i B s) := by
  apply (C.basis i _ inf_le_right).1
  have e := congrArg (secRes M (inf_le_inf k (le_refl (C.dom i)))) (C.decompose i s)
  rw [map_smulₛₗ,secRes_comp,secRes_comp] at e
  change C.coord i A (secRes M k s) • _ = _ • _
  rw [C.decompose,secRes_comp]
  exact e.symm

def changeOfFrame (i j : V) : holoRing (C.dom j ⊓ C.dom i) :=
  C.coord i _ (C.gen j)

theorem switch (s : analyticSections M B) {x : V} (hx : x ∈ B)
    (hi : x ∈ C.dom i) (hj : x ∈ C.dom j) :
    (C.changeOfFrame i j).val ⟨x,hj,hi⟩ * (C.coord j B s).val ⟨x,hx,hj⟩ =
      (C.coord i B s).val ⟨x,hx,hi⟩ := by
  have e := congrArg (C.coord i (B ⊓ C.dom j)) (C.decompose j s)
  rw [map_smulₛₗ,C.coord_res,C.coord_res] at e
  rw [mul_comm]
  exact congrArg (fun a : holoRing ((B ⊓ C.dom j) ⊓ C.dom i) => a.val ⟨x,⟨hx,hj⟩,hi⟩) e

theorem change_self (i : V) : C.changeOfFrame i i = 1 := by
  apply (C.basis i _ inf_le_right).1
  change C.coord i _ (C.gen i) • _ = (1 : holoRing (C.dom i ⊓ C.dom i)) • _
  rw [C.decompose,one_smul]

theorem change_comp {x : V} {k : V}
    (hi : x ∈ C.dom i) (hj : x ∈ C.dom j) (hk : x ∈ C.dom k) :
    (C.changeOfFrame i j).val ⟨x,hj,hi⟩ * (C.changeOfFrame j k).val ⟨x,hk,hj⟩ =
      (C.changeOfFrame i k).val ⟨x,hk,hi⟩ :=
  C.switch (C.gen k) hk hi hj

end LineCover

end QHD.StacksBridge.Analytification
