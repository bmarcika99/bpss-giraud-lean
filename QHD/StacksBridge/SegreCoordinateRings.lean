import QHD.StacksBridge.RectangleRestriction
import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.Immersion

/-! # The image of the product chart and the powers of its diagonal ideal -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open scoped TensorProduct
open Stacks.Conormal

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  (p : X ⟶ Spec (.of K)) (A B : X.affineOpens)
variable [Algebra K X.functionField] {p}
  (hp : Coefficients (RingHom.id K) p) [Nonempty A.val] [Nonempty B.val]

variable (U : Submodule K X.functionField) (x y : X.functionField)

/-- Evaluate the product ring in the tensor square. The two copies of
the affine coordinate algebra generate it, since this is an affine
pullback. -/
theorem rect_image (hx : x ∈ U) (hy : y ∈ U) (nx : x ≠ 0) (ny : y ≠ 0)
    (hA : ∀ z, z ∈ coordinateAlgebra U x⁻¹ ↔ ∃ r, generic X A.val r = z)
    (hB : ∀ z, z ∈ coordinateAlgebra U y⁻¹ ↔ ∃ r, generic X B.val r = z)
    (z : X.functionField ⊗[K] X.functionField) :
    z ∈ coordinateAlgebra (segre U) (x⁻¹ ⊗ₜ[K] y⁻¹) ↔ ∃ r, rectValue A B hp r = z := by
  let R := coordinateAlgebra (segre U) (x⁻¹ ⊗ₜ[K] y⁻¹)
  let f := rectValue A B hp
  let S : Subalgebra K (X.functionField ⊗[K] X.functionField) :=
    { carrier := Set.range f
      zero_mem' := ⟨0, map_zero f⟩
      one_mem' := ⟨1, map_one f⟩
      add_mem' := by
        rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩
        exact ⟨r+s, map_add f r s⟩
      mul_mem' := by
        rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩
        exact ⟨r*s, map_mul f r s⟩
      algebraMap_mem' := fun k => ⟨_, rect_scalar A B hp k⟩ }
  have le : R ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨t, ht, rfl⟩
    change (x⁻¹ ⊗ₜ[K] y⁻¹) * t ∈ S
    refine segre_ind ht (P := fun u => (x⁻¹ ⊗ₜ[K] y⁻¹) * u ∈ S) ?_
      (fun r s hr hs => by rw [mul_add]; exact S.add_mem hr hs)
    intro a ha b hb
    obtain ⟨r, hr⟩ := (hA _).mp (Algebra.subset_adjoin (scale_mem x⁻¹ ha))
    obtain ⟨s, hs⟩ := (hB _).mp (Algebra.subset_adjoin (scale_mem y⁻¹ hb))
    refine ⟨fromLeft p A B r * fromRight p A B s, ?_⟩
    change rectValue A B hp _ = _
    rw [map_mul, rect_left, rect_right, hr, hs, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have mem (a : X.functionField) (ha : a ∈ U) (b : X.functionField) (hb : b ∈ U) :
      (x⁻¹ * a) ⊗ₜ[K] (y⁻¹ * b) ∈ R := by
    rw [← Algebra.TensorProduct.tmul_mul_tmul]
    exact Algebra.subset_adjoin (scale_mem _ (pure_mem ha hb))
  have hl : coordinateAlgebra U x⁻¹ ≤ R.comap
      (Algebra.TensorProduct.includeLeft : X.functionField →ₐ[K] X.functionField ⊗[K] X.functionField) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    change (x⁻¹ * a) ⊗ₜ[K] (1 : X.functionField) ∈ R
    simpa only [inv_mul_cancel₀ ny] using mem a ha y hy
  have hr : coordinateAlgebra U y⁻¹ ≤ R.comap
      (Algebra.TensorProduct.includeRight : X.functionField →ₐ[K] X.functionField ⊗[K] X.functionField) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨b, hb, rfl⟩
    change (1 : X.functionField) ⊗ₜ[K] (y⁻¹ * b) ∈ R
    simpa only [inv_mul_cancel₀ nx] using mem x hx b hb
  have top : ⊤ ≤ R.toSubring.comap f := by
    rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout (rectangle_pushout p A B)]
    refine Subring.closure_le.mpr ?_
    rintro _ (⟨a,rfl⟩ | ⟨b,rfl⟩)
    · change rectValue A B hp (fromLeft p A B a) ∈ R
      rw [rect_left]
      exact hl ((hA _).mpr ⟨a,rfl⟩)
    · change rectValue A B hp (fromRight p A B b) ∈ R
      rw [rect_right]
      exact hr ((hB _).mpr ⟨b,rfl⟩)
  refine ⟨fun h => le h, ?_⟩
  rintro ⟨r,rfl⟩
  exact top (show r ∈ (⊤ : Subring Γ(pullback p p,(rectangle p A B).val)) from trivial)

theorem product_power_image {R T : Type*} [CommRing R] [CommRing T] [Algebra K T]
    (f : R →+* T) (I : Ideal R) (J : Submodule K T)
    (e : ∀ z, z ∈ J ↔ ∃ r ∈ I, f r = z) (n : ℕ) (z : T) :
    z ∈ J ^ (n + 1) ↔ ∃ r ∈ I ^ (n + 1), f r = z := by
  induction n generalizing z with
  | zero => simpa only [zero_add, pow_one] using e z
  | succ n ih =>
    rw [pow_succ J (n + 1), pow_succ I (n + 1)]
    constructor
    · intro hz
      refine Submodule.mul_induction_on hz
        (C := fun z => ∃ r ∈ I ^ (n + 1) * I, f r = z) ?_ ?_
      · intro a ha b hb
        obtain ⟨u, hu, rfl⟩ := (ih a).mp ha
        obtain ⟨v, hv, rfl⟩ := (e b).mp hb
        exact ⟨u * v, Ideal.mul_mem_mul hu hv, map_mul f _ _⟩
      · rintro a b ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
        exact ⟨u + v, (I ^ (n + 1) * I).add_mem hu hv, map_add f _ _⟩
    · rintro ⟨r, hr, rfl⟩
      refine Submodule.mul_induction_on hr (C := fun r => f r ∈ J ^ (n + 1) * J) ?_ ?_
      · intro a ha b hb
        rw [map_mul]
        exact Submodule.mul_mem_mul ((ih _).mpr ⟨a,ha,rfl⟩) ((e _).mpr ⟨b,hb,rfl⟩)
      · intro a b ha hb
        rw [map_add]
        exact Submodule.add_mem _ ha hb

theorem rect_power {i : X.functionField ⊗[K] X.functionField}
    (e : ∀ z, z ∈ coordinateAlgebra (segre U) i ↔ ∃ r, rectValue A B hp r = z)
    (q : ℕ) (z : X.functionField ⊗[K] X.functionField) :
    z ∈ diagonalPower U i (q + 1) ↔
      ∃ r ∈ chartIdeal (pullback.diagonal p) (rectangle p A B) ^ (q + 1),
        rectValue A B hp r = z := by
  let I := chartIdeal (pullback.diagonal p) (rectangle p A B)
  have he (r : Γ(pullback p p,(rectangle p A B).val)) :
      r ∈ I ↔ diagonalMul K X.functionField (rectValue A B hp r) = 0 := by
    rw [← rect_diagonal]
    exact ⟨fun h => (congrArg (generic X (onDiag p A B)) (show (pullback.diagonal p).app
      (rectangle p A B).val r = 0 from h)).trans (map_zero (generic X (onDiag p A B))),
      fun h => generic_injective (X := X) (onDiag p A B)
        (h.trans (map_zero (generic X (onDiag p A B))).symm)⟩
  rw [diagonalPower]
  apply product_power_image (rectValue A B hp) I
  intro t
  constructor
  · intro ht
    obtain ⟨r,rfl⟩ := (e t).mp ht.1
    exact ⟨r,(he r).mpr ht.2,rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨(e _).mpr ⟨r,rfl⟩, (he r).mp hr⟩

end QHD.StacksBridge.Noether
