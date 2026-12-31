import QHD.StacksBridge.SegreRectangles

/-! # Finite Segre coordinates, including redundant and vanishing entries -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

theorem span_segre_pairs {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra K R]
    {ι : Type*} (a : ι → R) :
    Submodule.span K (Set.range fun ij : ι × ι => a ij.1 ⊗ₜ[K] a ij.2) =
      segre (Submodule.span K (Set.range a)) := by
  let U := Submodule.span K (Set.range a)
  let W := Submodule.span K (Set.range fun ij : ι × ι => a ij.1 ⊗ₜ[K] a ij.2)
  have gen (i : ι) : a i ∈ U := Submodule.subset_span (Set.mem_range_self i)
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨ij, rfl⟩
    exact pure_mem (gen _) (gen _)
  · intro z hz
    refine segre_ind hz (P := fun t => t ∈ W) ?_ (fun _ _ => W.add_mem)
    intro x hx y hy
    have right (i : ι) : U ≤ W.comap (TensorProduct.mk K R R (a i)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span (show a i ⊗ₜ[K] a j ∈
        Set.range (fun ij : ι × ι => a ij.1 ⊗ₜ[K] a ij.2) from ⟨(i,j),rfl⟩)
    have left : U ≤ W.comap ((TensorProduct.mk K R R).flip y) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact right i hy
    exact left hx

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {L : X.Modules} [IsInvertibleModule X L] {ι : Type*} {s : ι → Γ(L, ⊤)}
  {U V W : X.Opens}

variable [Algebra K X.functionField] {p : X ⟶ Spec (.of K)} {a : ι → X.functionField}

/-- A finset of distinct nonzero pure tensors. Despite possible
coincidences among pure tensors, the diagonal preimages still cover. -/
theorem segre_labels [Finite ι] (hs : ChartGenerators p s) (ha : RationalLabels s a) :
    ∃ (b : Finset (X.functionField ⊗[K] X.functionField)) (j k : ↥b → ι),
      Submodule.span K (b : Set _) = segre (Submodule.span K (Set.range a)) ∧
      (∀ x : ↥b, a (j x) ⊗ₜ[K] a (k x) = x.val) ∧
      (∀ x : ↥b, a (j x) ≠ 0 ∧ a (k x) ≠ 0) ∧
      ∀ y : X, ∃ x : ↥b, y ∈ nvCover s (j x) ⊓ nvCover s (k x) := by
  let f (z : ι × ι) := a z.1 ⊗ₜ[K] a z.2
  obtain ⟨b, l, hl, hn, hb⟩ := finite_nonzero_labels f
  refine ⟨b, fun x => (l x).1, fun x => (l x).2,
    (label_span hl hb).trans (span_segre_pairs a), hl, ?_, ?_⟩
  · intro x
    have nz : a (l x).1 ⊗ₜ[K] a (l x).2 ≠ 0 := fun h => hn x ((hl x).symm.trans h)
    exact ⟨fun h => nz (by rw [h, TensorProduct.zero_tmul]),
      fun h => nz (by rw [h, TensorProduct.tmul_zero])⟩
  · intro y
    obtain ⟨i, hi⟩ := hs.1 y
    have h := (ha.1 i).mpr ⟨⟨y,hi⟩⟩
    have nz : f (i,i) ≠ 0 := fun h0 => mul_ne_zero h h
      ((congrArg (diagonalMul K X.functionField) h0).trans (map_zero (diagonalMul K X.functionField)))
    let x : ↥b := ⟨f (i,i), hb _ nz⟩
    have e : a (l x).1 * a (l x).2 = a i * a i :=
      congrArg (diagonalMul K X.functionField) (hl x)
    exact ⟨x, label_support ha e hi⟩

theorem pair_inverse {R : Type u} [Field R] {K : Type u} [Field K] [Algebra K R]
    {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x ⊗ₜ[K] y) * (x⁻¹ ⊗ₜ[K] y⁻¹) = 1 := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hx, mul_inv_cancel₀ hy] <;> rfl

theorem pair_weight {R : Type u} [Field R] {K : Type u} [Field K] [Algebra K R]
    (x y r t : R) (d : ℕ) :
    diagonalMul K R (((x⁻¹ ⊗ₜ[K] y⁻¹) * (r ⊗ₜ[K] t)) ^ d) =
      ((y⁻¹ * t) * (x⁻¹ * r)) ^ d := by
  rw [map_pow, Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg (fun z : R => z ^ d) (mul_comm (x⁻¹ * r) (y⁻¹ * t))

end QHD.StacksBridge.Noether
