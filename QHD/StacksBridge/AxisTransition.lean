import QHD.StacksBridge.AxisReading
import QHD.Log.LaurentDegree

/-! # Changes of equation on the two standard affine lines

The restrictions of the two polynomial quotients specify the Laurent
coordinate. Surjectivity and the Laurent unit for each equation follow
from the chart restrictions and the equality of the restricted ideals.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}

namespace RationalPair
open LaurentPolynomial

variable {F : RationalPair ρ f E O S L atlas}
    [Algebra K Γ(X,F.opens.U)] [Algebra K Γ(X,F.opens.V)]
    {D : AxisPatch F.left} {D' : AxisPatch F.right}

private theorem restrict_equation (h : U'.val ≤ U.val) (I : X.IdealSheafData)
    (x : Γ(X,U.val)) (hx : ∀ t, t ∈ I.ideal U ↔ x ∣ t) :
    I.ideal U' = Ideal.span {X.presheaf.map (homOfLE h).op x} := by
  have he : I.ideal U = Ideal.span {x} := by
    ext t
    rw [hx,Ideal.mem_span_singleton]
  rw [← I.map_ideal' (U := U') (V := U) (homOfLE h).op,he,Ideal.map_span,
    Set.image_singleton] <;> rfl

structure AxisTransition (F : RationalPair ρ f E O S L atlas)
    [Algebra K Γ(X,F.opens.U)] [Algebra K Γ(X,F.opens.V)]
    (D : AxisPatch F.left) (D' : AxisPatch F.right) where
  proj : ι → Γ(X,F.opens.over) →+* LaurentPolynomial K
  kernel : ∀ i r, proj i r = 0 ↔ r ∈ (E i).ideal ⟨F.opens.over,F.affineOver⟩
  left : ∀ i t, proj i (X.presheaf.map (homOfLE F.opens.l).op t) = ((D.axis i).proj t).toLaurent
  right : ∀ i t, proj i (X.presheaf.map (homOfLE F.opens.r).op t) =
    invert ((D'.axis i).proj t).toLaurent

namespace AxisTransition

variable (b : AxisTransition F D D')

include b

theorem onto (i : ι) : Function.Surjective (b.proj i) := by
  intro f
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow f
  obtain ⟨r,hr⟩ := (D.axis i).onto p
  refine ⟨X.presheaf.map (homOfLE F.opens.l).op r *
    (X.presheaf.map (homOfLE F.opens.r).op (D'.axis i).z)^n,?_⟩
  rw [map_mul,map_pow,b.left,b.right,hr,(D'.axis i).coord,Polynomial.toLaurent_X,
    invert_T,T_pow,hp,mul_assoc,← T_add,show (n : ℤ) + n * (-1) = 0 by ring,T_zero,mul_one]

theorem meets (i : ι) : F.overlap.ringData.places.meets i := by
  by_contra hn
  have h := (F.overlap.ringData.mem_of_order (i := i) 1).mpr (Or.inr hn)
  have he := (b.kernel i 1).mpr h
  rw [map_one] at he
  exact one_ne_zero he

def quotient (i : ι) :
    LaurentQuotient (atlas.branch i).chart F.overlap.ringData.j where
  proj := b.proj i
  onto := b.onto i
  kernel r := (b.kernel i r).trans (F.overlap.ringData.mem_iff_vanishes (b.meets i) r)
  scalar c := by
    let t := algebraMap K Γ(X,F.opens.U) c
    refine ⟨X.presheaf.map (homOfLE F.opens.l).op t,?_,?_⟩
    · exact (F.left_res.fields.ring_res t).trans (D.base c)
    · rw [b.left,show (D.axis i).proj t = Polynomial.C c from (D.axis i).proj.commutes c,
        Polynomial.toLaurent_C]

theorem from_left (i : ι) (t : Γ(X,F.opens.U)) :
    (b.quotient i).Represents (F.left.ringData.j t) ((D.axis i).proj t).toLaurent :=
  ⟨_,F.left_res.fields.ring_res t,b.left i t⟩

theorem from_right (i : ι) (t : Γ(X,F.opens.V)) :
    (b.quotient i).Represents (F.right.ringData.j t) (invert ((D'.axis i).proj t).toLaurent) :=
  ⟨_,F.right_res.fields.ring_res t,b.right i t⟩

theorem ratios (k : ι) : ∃ r : Γ(X,F.opens.over),
    F.right.ringData.j (D'.x k) = F.left.ringData.j (D.x k) * F.overlap.ringData.j r ∧
    ∀ i, ∃ (c : K) (n : ℤ), c ≠ 0 ∧ b.proj i r = C c * T n := by
  let x := X.presheaf.map (homOfLE F.opens.l).op (D.x k)
  let y := X.presheaf.map (homOfLE F.opens.r).op (D'.x k)
  have he : Ideal.span {x} = Ideal.span {y} :=
    (restrict_equation (U := ⟨F.opens.U,F.opens.affineU⟩)
      (U' := ⟨F.opens.over,F.affineOver⟩) F.opens.l (E k) (D.x k) (D.equation k)).symm.trans
      (restrict_equation (U := ⟨F.opens.V,F.opens.affineV⟩)
        (U' := ⟨F.opens.over,F.affineOver⟩) F.opens.r (E k) (D'.x k) (D'.equation k))
  obtain ⟨r,hr⟩ := (show x ∣ y by
    rw [← Ideal.mem_span_singleton,he,Ideal.mem_span_singleton] <;> exact dvd_refl _)
  obtain ⟨t,ht⟩ := (show y ∣ x by
    rw [← Ideal.mem_span_singleton,← he,Ideal.mem_span_singleton] <;> exact dvd_refl _)
  have hx : F.overlap.ringData.j x = F.left.ringData.j (D.x k) :=
    F.left_res.fields.ring_res _
  have hy : F.overlap.ringData.j y = F.right.ringData.j (D'.x k) :=
    F.right_res.fields.ring_res _
  have inv : r*t = 1 := by
    apply F.overlap.ringData.normal.injective
    apply mul_left_cancel₀ (D.equation_ne k)
    rw [← hx,← map_mul,← mul_assoc,← hr,← ht,map_one,mul_one]
  refine ⟨r,by rw [← hy,← hx,hr,map_mul],?_⟩
  intro i
  exact AffineAxis.laurent_unit (u := b.proj i r) (v := b.proj i t)
    (by rw [← map_mul,inv,map_one])

end AxisTransition
end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisTransition.onto
#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisTransition.quotient
#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisTransition.ratios
