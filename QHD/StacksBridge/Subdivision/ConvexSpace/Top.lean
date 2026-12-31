/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou

Modified for QHD. Adapted from Excision/ConvexSpace/Top.lean at
https://github.com/joelriou/excision/tree/02835fdc95a29a21498c623bc9c3da1b61128e0d
with local imports and only the material needed for singular subdivision.
The Apache 2.0 license is included in QHD/StacksBridge/Subdivision/LICENSE.
-/
module

public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
public import Mathlib.Geometry.Convex.ConvexSpace.ToSSet
public import QHD.StacksBridge.Subdivision.ConvexSpace.StdSimplex

/-! # Affine simplices as singular simplices -/

@[expose] public section

set_option maxHeartbeats 1200000

open CategoryTheory Convexity Opposite Simplicial

namespace Convexity

/-- The inclusion of `StdSimplex ℝ α` to `α → ℝ`, as an affine map. -/
@[simps]
def StdSimplex.ι {α : Type*} :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ α) (α → ℝ) where
  toFun s := s.weights
  isAffineMap_toFun.map_sConvexComb s := by
    funext i
    rw [sConvexComb_map, iConvexComb_eq_sum, StdSimplex.weights_sConvexComb]
    simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply]

@[fun_prop]
lemma StdSimplex.continuous_of_affineMap' {ι₁ ι₂ : Type*} [Finite ι₂]
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₁) (StdSimplex ℝ ι₂)) :
    Continuous s := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι₂).continuous_iff]
  change Continuous (StdSimplex.ι.comp s)
  fun_prop

/-- The continuous map in `C(stdSimplex ℝ ι₁, stdSimplex ℝ ι₂)` that is given
by an affine map from `StdSimplex ℝ ι₁` to `StdSimplex ℝ ι₂`. -/
noncomputable def ConvexSpace.AffineMap.toContinuousMap
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₁) (StdSimplex ℝ ι₂)) :
    C(StdSimplex ℝ ι₁, StdSimplex ℝ ι₂) where
  toFun := s

lemma ConvexSpace.AffineMap.toContinuousMap_comp
    {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (s : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₂) (StdSimplex ℝ ι₃))
    (t : ConvexSpace.AffineMap ℝ (StdSimplex ℝ ι₁) (StdSimplex ℝ ι₂)) :
    (s.comp t).toContinuousMap = s.toContinuousMap.comp t.toContinuousMap := by
  ext
  simp [toContinuousMap]

@[simp]
lemma ConvexSpace.AffineMap.toContinuousMap_id
    (ι : Type*) [Fintype ι] :
    (ConvexSpace.AffineMap.id (StdSimplex ℝ ι)).toContinuousMap = .id _ := rfl

/-- The inclusion of affine maps into continuous maps between standard simplices,
as a morphism of simplicial sets. -/
noncomputable def StdSimplex.toSSetNatTrans (ι : Type*) [Fintype ι] :
    ConvexSpace.toSSet ℝ (StdSimplex ℝ ι) ⟶
      TopCat.toSSet.obj (.of (StdSimplex ℝ ι)) where
  app _ := ↾((TopCat.toSSetObjEquiv _ _).symm ∘ ConvexSpace.AffineMap.toContinuousMap)

@[simp]
lemma StdSimplex.toSSetNatTrans_app_apply {n : ℕ} {ι : Type*} [Fintype ι]
    (x : ConvexSpace.AffineMap ℝ (StdSimplex ℝ (Fin (n + 1))) (StdSimplex ℝ ι)) :
    (StdSimplex.toSSetNatTrans ι).app (op ⦋n⦌) x =
      (TopCat.toSSetObjEquiv _ _).symm x.toContinuousMap := rfl

@[reassoc]
lemma StdSimplex.toSSetNatTrans_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) :
    (StdSimplex.affineMap f).toSSetMap ≫ StdSimplex.toSSetNatTrans _ =
    StdSimplex.toSSetNatTrans _ ≫
      TopCat.toSSet.map (SimplexCategory.toTop₀.map f) := rfl

end Convexity
