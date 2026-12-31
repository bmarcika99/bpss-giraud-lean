/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou

Modified for QHD. Adapted from Excision/SingularHomology/NatTrans.lean at
https://github.com/joelriou/excision/tree/02835fdc95a29a21498c623bc9c3da1b61128e0d
with local imports and only the material needed for singular subdivision.
The Apache 2.0 license is included in QHD/StacksBridge/Subdivision/LICENSE.
-/
module

public import QHD.StacksBridge.Subdivision.SingularHomology.Basic

/-! # Natural transformations on singular chains -/

@[expose] public section

set_option maxHeartbeats 1200000

universe w v u

open CategoryTheory Limits Simplicial

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C]
  [Preadditive C]

namespace singularChainComplexFunctor

variable {R : C} {n : ℕ} {F : TopCat.{w} ⥤ C}

/-- Constructor for natural transformations from the functor of `n`-singular chains. -/
noncomputable def natTransMk (f : R ⟶ F.obj (SimplexCategory.toTop.{w} ^⦋n⦌)) :
    (singularChainComplexFunctor C).obj R ⋙ HomologicalComplex.eval _ _ n ⟶ F where
  app X := Sigma.desc (fun s ↦ f ≫ F.map s.down)
  naturality {X Y} g := Sigma.hom_ext _ _ (fun s ↦ by
    simp [singularChainComplexFunctor, SSet.chainComplexFunctor, ← Functor.map_comp]
    rfl)

@[reassoc (attr := simp)]
lemma ι_natTransMk (f : R ⟶ F.obj (SimplexCategory.toTop.{w} ^⦋n⦌))
    (X : TopCat.{w}) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    dsimp% X.ιSingularChainComplex s ≫ (natTransMk f).app X =
      f ≫ F.map s.down :=
  Sigma.ι_comp_desc ..

lemma natTrans_ext
    {f g : (singularChainComplexFunctor C).obj R ⋙ HomologicalComplex.eval _ _ n ⟶ F}
    (h : TopCat.ιSingularChainComplex _ (TopCat.toSSet.univObj n) ≫ f.app _ =
      TopCat.ιSingularChainComplex _ (TopCat.toSSet.univObj n) ≫ g.app _) :
    f = g := by
  ext X
  refine Sigma.hom_ext _ _ (fun s ↦ ?_)
  simpa [← NatTrans.naturality] using! h =≫ F.map s.down

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma natTransMk_zero :
    natTransMk (0 : R ⟶ F.obj (SimplexCategory.toTop.{w} ^⦋n⦌)) = 0 :=
  natTrans_ext (by simp)

end singularChainComplexFunctor

end AlgebraicTopology
