import QHD.StacksBridge.AxisReading
import QHD.StacksBridge.NonedgeSeparation
import QHD.StacksBridge.BranchVisibility

/-! # Scalar sections on a standard affine line

Divide by the cycle equation before passing to the component. The
quotient is independent of the lift, and every polynomial lifts.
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


variable [O.IsCoherent] {B : FramedOpen ρ f E O S L atlas U}

theorem FramedOpen.scalar_equal (B : FramedOpen ρ f E O S L atlas U)
    (hi : B.ringData.places.meets i) (hW : 0 ≤ W) {d s t : H}
    (g : (atlas.branch i).chart.Generator (W i) d)
    (hd : (atlas.branch i).chart.top (W i) d ∈ (atlas.branch i).chart.R)
    {x y : fieldSections ρ f (onComponent E O W i) U.val}
    (hx : B.functions.Represents W i (d*s) x)
    (hy : B.functions.Represents W i (d*t) y) :
    x = y ↔ (atlas.branch i).chart.vanishes (s-t) := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  change projectBranch ρ f E O W i U.val z = projectBranch ρ f E O W i U.val w ↔ _
  rw [B.function_eq hW]
  let C := (atlas.branch i).chart
  have he : C.top (W i) (B.functions.rep W z) - C.top (W i) (B.functions.rep W w) =
      (s-t) * C.top (W i) d := by
    rw [hz,hw]
    unfold Chart.top
    ring
  constructor
  · intro h
    have hh := h hi
    rw [he] at hh
    exact g.cancel hh
  · intro h _
    rw [he]
    exact h.mul hd

namespace AxisPatch

variable [Algebra K Γ(X,U.val)] {D : AxisPatch B}

def Code (D : AxisPatch B) (W : ICycle ι) (i : ι)
    (x : fieldSections ρ f (onComponent E O W i) U.val) (p : Polynomial K) : Prop :=
  ∃ t : Γ(X,U.val), B.functions.Represents W i (D.weight W * B.ringData.j t) x ∧
    (D.axis i).proj t = p

variable {x y : fieldSections ρ f (onComponent E O W i) U.val} {p q : Polynomial K}

theorem Code.equal_iff (hx : D.Code W i x p) (hy : D.Code W i y q) (hW : 0 ≤ W) :
    x = y ↔ p = q := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨u,hu,rfl⟩ := hy
  rw [B.scalar_equal (D.meets i) hW (D.generator hW i) (D.top_mem hW i) ht hu,
    ← map_sub,← D.kernel,map_sub,sub_eq_zero]

theorem Code.add (hx : D.Code W i x p) (hy : D.Code W i y q) :
    D.Code W i (x+y) (p+q) := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨u,hu,rfl⟩ := hy
  refine ⟨t+u,?_,map_add _ _ _⟩
  rw [map_add,mul_add]
  exact ht.add hu

theorem Code.smul (hx : D.Code W i x p) (k : K) :
    D.Code W i (k • x) (k • p) := by
  obtain ⟨t,ht,rfl⟩ := hx
  refine ⟨algebraMap K Γ(X,U.val) k * t,?_,?_⟩
  · rw [map_mul,D.base,mul_left_comm,← Algebra.smul_def]
    exact ht.coeff k
  · rw [map_mul,AlgHom.commutes,Algebra.smul_def]

theorem codes (D : AxisPatch B) (W : ICycle ι) (i : ι)
    (x : fieldSections ρ f (onComponent E O W i) U.val) : ∃ p, D.Code W i x p := by
  obtain ⟨z,hz⟩ := projectBranch_onto ρ f E O W i U x
  obtain ⟨v,hv⟩ := divide_product (S := O) E U D.x D.equation W z
  refine ⟨_,B.unit v,⟨z,?_,hz⟩,rfl⟩
  rw [B.function_rep,← hv,map_smul,smul_eq_mul,map_mul]
  <;> rfl

theorem realizes (D : AxisPatch B) (W : ICycle ι) (i : ι) (p : Polynomial K) :
    ∃ x, D.Code W i x p := by
  obtain ⟨t,ht⟩ := (D.axis i).onto p
  letI : O.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent O
  obtain ⟨w,hw⟩ := (affine_multiple (F := O) (integralCycleIdeal E W) U
    (equationProduct D.x W • B.unit.symm t)).mpr
      (Submodule.smul_mem_smul (D.product_mem W) Submodule.mem_top)
  refine ⟨projectBranch ρ f E O W i U.val w,t,⟨w,?_,rfl⟩,ht⟩
  rw [B.function_rep,hw,map_smul,B.unit.apply_symm_apply,smul_eq_mul,map_mul]
  <;> rfl

theorem scalar_map (D : AxisPatch B) (hW : 0 ≤ W) (i : ι) :
    ∃ p : fieldSections ρ f (onComponent E O W i) U.val →ₗ[K] Polynomial K,
      ∀ x, D.Code W i x (p x) := by
  choose p hp using D.codes W i
  exact ⟨{ toFun := p
           map_add' := fun x y => ((hp _).equal_iff ((hp x).add (hp y)) hW).mp rfl
           map_smul' := fun k x => ((hp _).equal_iff ((hp x).smul k) hW).mp rfl },hp⟩

end AxisPatch
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.scalar_equal
#print axioms QHD.StacksBridge.OpenCech.AxisPatch.realizes
#print axioms QHD.StacksBridge.OpenCech.AxisPatch.scalar_map
