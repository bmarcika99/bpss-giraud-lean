/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou

Modified for QHD. Adapted from Excision/ConvexSpace/StdSimplex.lean at
https://github.com/joelriou/excision/tree/02835fdc95a29a21498c623bc9c3da1b61128e0d
with local imports and only the material needed for singular subdivision.
The Apache 2.0 license is included in QHD/StacksBridge/Subdivision/LICENSE.
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-! # Barycentric subdivision of affine simplices -/

@[expose] public section

set_option maxHeartbeats 1200000

namespace Convexity

namespace StdSimplex

lemma map_subBarycenter_of_injective
    {K : Type*} [Field K] [CharZero K] [LinearOrder K] [IsStrictOrderedRing K]
    {M N : Type*} [DecidableEq N] (S : Finset M) (hS : S.Nonempty)
    (f : M → N) (hf : Function.Injective f) :
    map f (subBarycenter (K := K) S hS) =
      subBarycenter (Finset.image f S) (by simpa) := by
  apply StdSimplex.ext
  rw [weights_map, weights_subBarycenter, weights_subBarycenter,
    Finsupp.mapDomain_finsetSum, Finset.sum_image hf.injOn,
    Finset.card_image_of_injective _ hf]
  simp only [Finsupp.mapDomain_single]

end StdSimplex

namespace ConvexSpace.AffineMap

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {Y : Type*} [ConvexSpace K Y] {Z : Type*} [ConvexSpace K Z]

section

variable {M : Type*} (f : ConvexSpace.AffineMap K (StdSimplex K M) Y)

/-- Given an affine map from the standard simplex with vertices `M` and
a nonempty finite subset `S` of `M`, this is the image of the isobarycenter
of the face of the standard simplex corresponding to `S`. -/
noncomputable def subBarycenter (S : Finset M) (hS : S.Nonempty) : Y :=
  f (.subBarycenter S hS)

@[simp]
lemma subBarycenter_single (m : M) :
    f.subBarycenter {m} (by simp) = f (.single m) := by
  simp [subBarycenter]

lemma subBarycenter_comp_of_injective
    [DecidableEq M] {N : Type*} (S : Finset N) (hS : S.Nonempty)
    (g : N → M) (hg : Function.Injective g) :
    (f.comp (StdSimplex.affineMap (R := K) g)).subBarycenter S hS =
      f.subBarycenter (Finset.image g S) (by simpa) := by
  simp [subBarycenter, StdSimplex.map_subBarycenter_of_injective _ _ _ hg]

/-- The image of the isobarycenter of the standard simplex by an affine map. -/
noncomputable abbrev barycenter [Nonempty M] [Fintype M] : Y := f .barycenter

end

@[simp]
lemma barycenter_fin_one (f : ConvexSpace.AffineMap K (StdSimplex K (Fin 1)) Y) :
    f.barycenter = f (.single 0) := by
  simp [barycenter]

lemma subBarycenter_mk_comp_of_injective {M N : Type*} [DecidableEq N]
    (f : N → Y) (S : Finset M) (hS : S.Nonempty) (g : M → N)
    (hg : Function.Injective g) :
    (StdSimplex.affineMapMk (R := K) (f ∘ g)).subBarycenter S hS =
      (StdSimplex.affineMapMk (R := K) f).subBarycenter (Finset.image g S)
        (by simpa) := by
  rw [← subBarycenter_comp_of_injective _ _ hS _ hg]
  congr
  aesop

section

variable {n : ℕ}

/-- Given an affine map `f` from the standard simplex of dimension `n - 1`,
a permutation `σ` of `Fin n` and `i : Fin n`, this is the image by `f`
of the isobarycenter of the face of the standard simplex corresponding
to `{ x : Fin n | i ≤ σ⁻¹ x}` (i.e. `{σ i, σ (i + 1), ..., σ (n - 1)}`). -/
noncomputable def sdVertex
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) : Y :=
  f.subBarycenter { x : Fin n | i ≤ σ⁻¹ x} ⟨σ i, by simp⟩

lemma sdVertex_def (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    f.sdVertex σ i = f.subBarycenter { x : Fin n | i ≤ σ⁻¹ x } ⟨σ i, by simp⟩ :=
  rfl

@[simp]
lemma sdVertex_zero
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin (n + 1))) Y)
    (σ : Equiv.Perm (Fin (n + 1))) :
    f.sdVertex σ 0 = f.barycenter := by
  simp [sdVertex_def, subBarycenter]

/-- The subsimplex of the affine simplex with `n` vertices corresponding
to the flag determined by `σ`. Its vertices are the images of the
barycenters of the nested faces. -/
noncomputable abbrev sd
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y) (σ : Equiv.Perm (Fin n)) :
    ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y :=
  StdSimplex.affineMapMk (f.sdVertex σ)

@[simp]
lemma sd_eq_self
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin 1)) Y) (σ : Equiv.Perm (Fin 1)) :
    f.sd σ = f := by
  apply StdSimplex.affineMap_ext
  intro i
  rw [Subsingleton.elim i (0 : Fin 1)]
  simp [sd]

/-- The composition `sd (σ 0) ∘ ... ∘ sd (σ (k - 1))` of `k` subdivision
operators `sd` on affine maps from the standard simplex to
a convex space `Y`, where `σ : Fin k → Equiv.Perm (Fin n)` is
a family of permutations. -/
@[no_expose]
noncomputable def sdIter (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y) {k : ℕ}
    (σ : Fin k → Equiv.Perm (Fin n)) :
    ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y := by
  induction k generalizing f with
  | zero => exact f
  | succ k hk => exact (hk f (σ ∘ Fin.succ)).sd (σ 0)

@[simp]
lemma sdIter_zero
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Fin 0 → Equiv.Perm (Fin n)) :
    f.sdIter σ = f := by
  rfl

lemma sdIter_succ
    (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y) {k : ℕ}
    (σ : Fin (k + 1) → Equiv.Perm (Fin n)) :
    f.sdIter σ = (f.sdIter (σ ∘ Fin.succ)).sd (σ 0) := by
  rfl

lemma comp_sd (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    (σ : Equiv.Perm (Fin n)) (g : ConvexSpace.AffineMap K Y Z) :
    g.comp (f.sd σ) = (g.comp f).sd σ := by
  rw [StdSimplex.comp_affineMapMk]
  rfl

lemma comp_sdIter (f : ConvexSpace.AffineMap K (StdSimplex K (Fin n)) Y)
    {k : ℕ} (σ : Fin k → Equiv.Perm (Fin n))
    (g : ConvexSpace.AffineMap K Y Z) :
    g.comp (f.sdIter σ) = (g.comp f).sdIter σ := by
  induction k with
  | zero => simp
  | succ k hk => simp [sdIter_succ, comp_sd, hk]

end

end ConvexSpace.AffineMap

end Convexity
