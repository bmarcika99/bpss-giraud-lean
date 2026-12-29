import QHD.StacksBridge.AffineRationalSections

/-! # The subspace of regular rational tuples

The subspace is defined entirely by rational coefficient tests. The
equivalence applies equally to scalars, logarithmic one-forms and top forms. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W D : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    {V : Type w} [AddCommGroup V] [Module H V] [Module K V] {r : Rows P V}
    [IsScalarTower K H V]

def regularTuples (T : Places atlas) (r : Rows P V) (D : ICycle ι) : Submodule K V where
  carrier := {y | T.fits r D y}
  zero_mem' := by
    intro p b
    rw [map_zero,mul_zero]
    exact (T.chart p).R.zero_mem
  add_mem' := by
    intro x y hx hy p b
    rw [map_add,mul_add]
    exact (T.chart p).R.add_mem (hx p b) (hy p b)
  smul_mem' := by
    intro k y hy p b
    rw [← IsScalarTower.algebraMap_smul H k y,map_smul,smul_eq_mul,mul_left_comm]
    exact (T.chart p).R.mul_mem ((T.chart p).R.algebraMap_mem k) (hy p b)

namespace AffineFrame

variable {B : AffineRingData E atlas U} [F.IsCoherent]
    (c : AffineFrame ρ f B F r) (hW : 0 ≤ W)

def toRegular : fieldSections ρ f (twisted E F W) U.val →ₗ[K] regularTuples B.places r W :=
  (c.rep W).codRestrict _ (fun x => (c.range_iff hW _).mp ⟨x,rfl⟩)

def sectionEquiv :
    fieldSections ρ f (twisted E F W) U.val ≃ₗ[K] regularTuples B.places r W :=
  LinearEquiv.ofBijective (c.toRegular hW) (by
    constructor
    · intro x y e
      exact c.inj W (congrArg Subtype.val e)
    · intro y
      obtain ⟨x,hx⟩ := (c.range_iff hW y.val).mpr y.property
      exact ⟨x,Subtype.ext hx⟩)

theorem sectionEquiv_apply (x : fieldSections ρ f (twisted E F W) U.val) :
    (c.sectionEquiv hW x).val = c.rep W x := rfl

theorem sectionEquiv_cut (hD : 0 ≤ D) (x : fieldSections ρ f (twisted E F W) U.val) :
    x ∈ (twistFlag ρ f E F W U.val).cut D ↔
      (c.sectionEquiv hW x).val ∈ regularTuples B.places r (W+D) :=
  c.cut_iff hW hD x

end AffineFrame
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AffineFrame.sectionEquiv
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.sectionEquiv_cut
