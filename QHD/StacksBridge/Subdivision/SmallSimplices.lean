/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou

Modified for QHD. Adapted from Excision/SmallSimplices.lean at
https://github.com/joelriou/excision/tree/02835fdc95a29a21498c623bc9c3da1b61128e0d
with local imports and only the material needed for singular subdivision.
The Apache 2.0 license is included in QHD/StacksBridge/Subdivision/LICENSE.
-/
module

public import QHD.StacksBridge.Subdivision.ConvexSpace.Diameter
public import QHD.StacksBridge.Subdivision.SingularHomology.Subdivision
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Subdivision subordinate to a cover by interiors -/

universe w

@[expose] public section

set_option maxHeartbeats 1200000

open AlgebraicTopology CategoryTheory Limits HomologicalComplex Simplicial Opposite

namespace TopCat

variable {X : TopCat.{w}} {ι : Type*} {U : ι → Set X}

attribute [local instance] Convexity.ConvexSpace.ofModule in
open Convexity in
/-- A common iteration count for all the pieces of one singular simplex. -/
lemma exists_sdIter_subordinate (hU : (⋃ i, interior (U i)) = Set.univ)
    {n : ℕ} (s : toSSet.obj X _⦋n⦌) :
    ∃ k : ℕ, ∀ σ : Fin k → Equiv.Perm (Fin (n + 1)),
      ∃ i : ι, Set.range (toSSetObjEquiv _ _ (toSSet.sdIter s σ)) ⊆ U i := by
  obtain ⟨f, rfl⟩ := (toSSetObjEquiv _ _).symm.surjective s
  let V (i : ι) : Set (StdSimplex ℝ (Fin (n + 1))) := f ⁻¹' (interior (U i))
  let α : StdSimplex ℝ (Fin (n + 1)) ≃ₜ (Set.range (StdSimplex.ι (α := Fin (n + 1)))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).toHomeomorph
  have : CompactSpace (Set.range (StdSimplex.ι (α := Fin (n + 1)))) :=
    isCompact_iff_compactSpace.mp (isCompact_range (by fun_prop))
  let V' (i : ι) := α '' (V i)
  obtain ⟨ε, hε₀, hε⟩ := CompactSpace.lebesgue_number_lemma V'
    (fun i ↦ by simpa [V', V] using f.continuous.isOpen_preimage _ isOpen_interior)
    (by simp [V', V, ← Set.image_iUnion, ← Set.preimage_iUnion, hU])
  let s₀ := ConvexSpace.AffineMap.id (R := ℝ) (StdSimplex ℝ (Fin (n + 1)))
  suffices ∃ (k : ℕ), ∀ (σ : Fin k → Equiv.Perm (Fin (n + 1))),
    (StdSimplex.ι.comp (s₀.sdIter σ)).diam ≤ ε by
      obtain ⟨k, hk⟩ := this
      refine ⟨k, fun σ ↦ ?_⟩
      obtain ⟨i, hi⟩ := hε (Set.range (α ∘ s₀.sdIter σ))
        (Set.range_nonempty _) (by
          have := hk σ
          dsimp [ConvexSpace.AffineMap.diam, Metric.diam] at this ⊢
          rw [Set.range_comp, ← isometry_subtypeVal.ediam_image]
          convert this
          aesop)
      refine ⟨i, ?_⟩
      rintro _ ⟨x, rfl⟩
      refine interior_subset ?_
      simpa [V', V, toSSet.sdIter_toSSetObjEquiv_symm] using! hi (Set.mem_range_self x)
  let δ := (StdSimplex.ι.comp s₀).diam
  have hδ : 0 ≤ δ := (StdSimplex.ι.comp s₀).diam_nonneg
  obtain h | h := hδ.lt_or_eq'
  · have hε' : 0 < ε / δ := by positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε' (y := (n / (n + 1) : ℝ)) (by
      rw [div_lt_one (by positivity)]
      simp)
    refine ⟨k, fun σ ↦ ?_⟩
    rw [ConvexSpace.AffineMap.comp_sdIter]
    refine ((StdSimplex.ι.comp s₀).diam_sdIter_le σ).trans
      (le_of_le_of_eq (mul_le_mul_of_nonneg_right hk.le (ConvexSpace.AffineMap.diam_nonneg _))
      (div_mul_cancel₀ ε h.ne'))
  · exact ⟨0, by simp [δ, h, hε₀.le]⟩

end TopCat
