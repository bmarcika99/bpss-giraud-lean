import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorSquareTensorShortExact

/-! # Exactness after sheafification on a trivializing cover

A kernel germ can be represented by a section in the kernel after shrinking.
Consequently exactness is only needed over the subopens of the chosen charts.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open PresheafOfModules

universe u

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {P Q T : PresheafOfModules.{u} (Osharp.obj ⋙ forget₂ CommRingCat RingCat)}

theorem small_kernel (f : P ⟶ Q) {x : X} {U : Opens X} (hx : x ∈ U)
    (a : ↑(TopCat.Presheaf.stalk P.presheaf x)) (ha : stalkMapL x f a = 0) :
    ∃ (W : Opens X) (_ : W ≤ U) (hw : x ∈ W) (s : P.obj (op W)),
      f.app (op W) s = 0 ∧ TopCat.Presheaf.germ P.presheaf W x hw s = a := by
  obtain ⟨V, hV, hv, t, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq P.presheaf a hx
  rw [stalkMapL_germ] at ha
  obtain ⟨W, hw, i, j, he⟩ := TopCat.Presheaf.germ_eq Q.presheaf (U := V) (V := V) x hv hv
    (f.app (op V) t) 0 (ha.trans (map_zero (TopCat.Presheaf.germ Q.presheaf V x hv).hom).symm)
  refine ⟨W, i.le.trans hV, hw, P.map i.op t, ?_,
    TopCat.Presheaf.germ_res_apply P.presheaf i x hw t⟩
  exact (PresheafOfModules.naturality_apply f i.op t).trans
    (he.trans (map_zero (Q.presheaf.map j.op).hom))

def exactOnSubopens (f : P ⟶ Q) (g : Q ⟶ T) (U : Opens X) : Prop :=
  ∀ V : Opens X, V ≤ U →
    Function.Injective (f.app (op V)) ∧ Function.Exact (f.app (op V)) (g.app (op V)) ∧
    Function.Surjective (g.app (op V))

theorem exact_at_germ (f : P ⟶ Q) (g : Q ⟶ T) {x : X} {U : Opens X}
    (hx : x ∈ U) (he : exactOnSubopens f g U) :
    Function.Injective (stalkMapL x f) ∧ Function.Exact (stalkMapL x f) (stalkMapL x g) ∧
    Function.Surjective (stalkMapL x g) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨V, hV, hv, t, ht, rfl⟩ := small_kernel f hx a ha
    have hz : t = 0 := (he V hV).1 (ht.trans (map_zero (f.app (op V)).hom).symm)
    rw [hz]
    exact map_zero (TopCat.Presheaf.germ P.presheaf V x hv).hom
  · intro a
    constructor
    · intro ha
      obtain ⟨V, hV, hv, t, ht, rfl⟩ := small_kernel g hx a ha
      obtain ⟨s, rfl⟩ := ((he V hV).2.1 t).mp ht
      exact ⟨TopCat.Presheaf.germ P.presheaf V x hv s, stalkMapL_germ x f V hv s⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨V, hV, hv, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq P.presheaf a hx
      have hz := ((he V hV).2.1 (f.app (op V) s)).mpr ⟨s, rfl⟩
      rw [stalkMapL_germ, stalkMapL_germ, hz]
      exact map_zero (TopCat.Presheaf.germ T.presheaf V x hv).hom
  · intro a
    obtain ⟨V, hV, hv, t, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq T.presheaf a hx
    obtain ⟨s, rfl⟩ := (he V hV).2.2 t
    exact ⟨TopCat.Presheaf.germ Q.presheaf V x hv s, stalkMapL_germ x g V hv s⟩

open SheafOfModules in
theorem exact_sheafify (f : P ⟶ Q) (g : Q ⟶ T) (w : f ≫ g = 0)
    (h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ exactOnSubopens f g U) :
    let L := moduleSheafification.{u,u,u,u} (Opens.grothendieckTopology ↥X)
      (Osharp := Osharp) (𝟙 Osharp.obj)
    ∃ hw : L.map f ≫ L.map g = 0, (ShortComplex.mk (L.map f) (L.map g) hw).ShortExact := by
  let L := moduleSheafification.{u,u,u,u} (Opens.grothendieckTopology ↥X)
    (Osharp := Osharp) (𝟙 Osharp.obj)
  have hw : L.map f ≫ L.map g = 0 := by
    rw [← Functor.map_comp, w, Functor.map_zero]
  refine ⟨hw, ?_⟩
  let D := ShortComplex.mk (L.map f) (L.map g) hw
  apply (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact D).mpr
  intro x
  obtain ⟨U, hx, he⟩ := h x
  obtain ⟨hi, hm, hs⟩ := exact_at_germ f g hx he
  let a := sheafifyStalkLinearEquiv P x
  let b := sheafifyStalkLinearEquiv Q x
  let c := sheafifyStalkLinearEquiv T x
  let F := stalkMapL x (SymPresentation.valHom (L.map f))
  let G := stalkMapL x (SymPresentation.valHom (L.map g))
  have hf : ∀ t, F (a t) = b (stalkMapL x f t) :=
    sheafifyStalkLinearEquiv_naturality f x
  have hg : ∀ t, G (b t) = c (stalkMapL x g t) :=
    sheafifyStalkLinearEquiv_naturality g x
  have hinj : Function.Injective F := by
    intro t s hts
    obtain ⟨t, rfl⟩ := a.surjective t
    obtain ⟨s, rfl⟩ := a.surjective s
    rw [hf, hf] at hts
    exact congrArg a (hi (b.injective hts))
  have hmid : Function.Exact F G := by
    intro y
    obtain ⟨t, rfl⟩ := b.surjective y
    rw [hg]
    constructor
    · intro ht
      obtain ⟨s, hs'⟩ := (hm t).mp (c.injective (ht.trans (map_zero c).symm))
      exact ⟨a s, (hf s).trans (congrArg b hs')⟩
    · rintro ⟨z, hz⟩
      obtain ⟨s, rfl⟩ := a.surjective z
      have ht := (hm t).mpr ⟨s, b.injective ((hf s).symm.trans hz)⟩
      exact (congrArg c ht).trans (map_zero c)
  have hsurj : Function.Surjective G := by
    intro y
    obtain ⟨t, rfl⟩ := c.surjective y
    obtain ⟨s, rfl⟩ := hs t
    exact ⟨b s, hg s⟩
  exact ModuleCat.shortComplex_shortExact _ hmid hinj hsurj

end QHD.StacksBridge.Noether
