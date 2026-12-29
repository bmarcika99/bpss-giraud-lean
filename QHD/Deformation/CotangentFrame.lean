import QHD.Deformation.DifferentialCover
import Mathlib.RingTheory.Ideal.Cotangent

/-! # The tangent frame from embedding dimension

At a rational point q reduce x - q(x) modulo the square of its ideal.
The product of two centered elements vanishes there. Any three basis
coordinates therefore give the required tangent vectors. -/

noncomputable section

namespace QHD.Deformation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

namespace Point

variable (q : A →ₐ[K] K)

abbrev ideal : Ideal A := RingHom.ker q.toRingHom

def centered : A →ₗ[K] ideal q where
  toFun x := ⟨x - algebraMap K A (q x), by
    change q (x - algebraMap K A (q x)) = 0
    rw [map_sub,q.commutes]
    exact sub_self _⟩
  map_add' x y := by
    apply Subtype.ext
    change x + y - algebraMap K A (q (x+y)) =
      (x - algebraMap K A (q x)) + (y - algebraMap K A (q y))
    rw [map_add,map_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    change c • x - algebraMap K A (q (c • x)) = c • (x - algebraMap K A (q x))
    rw [map_smul,smul_eq_mul,map_mul,smul_sub,Algebra.smul_def c (algebraMap K A _)]

def cotangent : A →ₗ[K] (ideal q).Cotangent :=
  ((ideal q).toCotangent.restrictScalars K).comp (centered q)

theorem onto : Function.Surjective (cotangent q) := by
  intro y
  obtain ⟨x,rfl⟩ := (ideal q).toCotangent_surjective y
  have hx : q x.val = 0 := x.property
  have h : centered q x.val = x := by
    apply Subtype.ext
    change x.val - algebraMap K A (q x.val) = x.val
    rw [hx,map_zero,sub_zero]
  exact ⟨x.val,congrArg (ideal q).toCotangent h⟩

theorem constant (c : K) : cotangent q (algebraMap K A c) = 0 := by
  have h : centered q (algebraMap K A c) = 0 := by
    apply Subtype.ext
    change algebraMap K A c - algebraMap K A (q (algebraMap K A c)) = 0
    rw [q.commutes]
    exact sub_self _
  change (ideal q).toCotangent (centered q (algebraMap K A c)) = 0
  rw [h,map_zero]

theorem product (x y : A) :
    cotangent q (x*y) = q x • cotangent q y + q y • cotangent q x := by
  let d := (ideal q).toCotangent.restrictScalars K
  change d (centered q (x*y)) = q x • d (centered q y) + q y • d (centered q x)
  rw [← map_smul d (q x) (centered q y),← map_smul d (q y) (centered q x),← map_add d]
  apply (ideal q).toCotangent_eq.mpr
  rw [pow_two]
  have h : (centered q (x*y) : A) -
      ((q x • centered q y + q y • centered q x : ideal q) : A) =
      (centered q x : A) * (centered q y : A) := by
    change x*y - algebraMap K A (q (x*y)) -
      (q x • (y - algebraMap K A (q y)) + q y • (x - algebraMap K A (q x))) =
      (x - algebraMap K A (q x)) * (y - algebraMap K A (q y))
    rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]
    ring
  rw [h]
  exact Ideal.mul_mem_mul (centered q x).property (centered q y).property

def tangent (l : (ideal q).Cotangent →ₗ[K] K) : TangentVector q 0 where
  d := l.comp (cotangent q)
  constants c := by rw [LinearMap.comp_apply,constant,map_zero]
  relative := map_zero _
  leibniz x y := by
    simp only [LinearMap.comp_apply,product,map_add,map_smul,smul_eq_mul]

theorem frame_exists (h : 3 ≤ Module.finrank K (ideal q).Cotangent) :
    Nonempty (SingularFrame K A) := by
  letI : Module.Finite K (ideal q).Cotangent :=
    Module.finite_of_finrank_pos (by omega : 0 < Module.finrank K (ideal q).Cotangent)
  let b := Module.finBasis K (ideal q).Cotangent
  let i : Fin (Module.finrank K (ideal q).Cotangent) := ⟨0,by omega⟩
  let j : Fin (Module.finrank K (ideal q).Cotangent) := ⟨1,by omega⟩
  let k : Fin (Module.finrank K (ideal q).Cotangent) := ⟨2,by omega⟩
  obtain ⟨x,hx⟩ := onto q (b i)
  obtain ⟨y,hy⟩ := onto q (b j)
  obtain ⟨z,hz⟩ := onto q (b k)
  refine ⟨⟨q,tangent q (b.coord i),tangent q (b.coord j),tangent q (b.coord k),
    x,y,z,?_⟩⟩
  have ij : i ≠ j := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  have ik : i ≠ k := by intro e; have h' : (0 : ℕ) = 2 := congrArg Fin.val e; omega
  have jk : j ≠ k := by intro e; have h' : (1 : ℕ) = 2 := congrArg Fin.val e; omega
  simp [volume,tangent,hx,hy,hz,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]

def singularFrame (h : 3 ≤ Module.finrank K (ideal q).Cotangent) : SingularFrame K A :=
  Classical.choice (frame_exists q h)

end Point
end QHD.Deformation

#print axioms QHD.Deformation.Point.product
#print axioms QHD.Deformation.Point.frame_exists
