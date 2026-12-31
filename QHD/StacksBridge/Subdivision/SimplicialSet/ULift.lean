/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou

Modified for QHD. Adapted from Excision/SimplicialSet/ULift.lean at
https://github.com/joelriou/excision/tree/02835fdc95a29a21498c623bc9c3da1b61128e0d
with local imports and only the material needed for singular subdivision.
The Apache 2.0 license is included in QHD/StacksBridge/Subdivision/LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import QHD.StacksBridge.Subdivision.Limits.SigmaConst

/-! # Change of universe for simplicial chains -/

universe v u

@[expose] public section

set_option maxHeartbeats 1200000

open CategoryTheory Limits

namespace SSet

variable {C : Type*} [Category* C] [HasCoproducts.{max u v} C] [Preadditive C]

/-- The isomorphism `(uliftFunctor.{v}.obj X).chainComplex R ≅ X.chainComplex R`
for `X : SSet.{u}` and `R : C`, as a natural isomorphism of
bifunctors `C ⥤ SSet.{u} ⥤ ChainComplex C ℕ`. -/
noncomputable def chainComplexFunctorULiftIso :
    haveI : HasCoproducts.{u} C := hasCoproducts_shrink
    (chainComplexFunctor.{max u v} C) ⋙
      (Functor.whiskeringLeft _ _ _).obj uliftFunctor.{v, u} ≅
    (chainComplexFunctor.{u} C) :=
  (Functor.postcompose₂.obj (AlgebraicTopology.alternatingFaceMapComplex C)).mapIso
    (Functor.isoWhiskerRight sigmaConstULiftIso.{v, u} (SimplicialObject.whiskering (Type u) C))

end SSet
