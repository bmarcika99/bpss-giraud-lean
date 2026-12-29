import QHD.StacksBridge.BranchProjection

/-! # Equality of sections on the affine part of a component

For the structure sheaf the residue is the normalized top coefficient.
For logarithmic fields both coordinates have to agree. Restricting to a
smaller open detects equality as soon as the same branch is visible. -/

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
    {i : ι} {t : ComponentSequences E O S L}

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

theorem function_eq [O.IsCoherent] (hW : 0 ≤ W) (i : ι)
    (x y : fieldSections ρ f (twisted E O W) U.val) :
    projectBranch ρ f E O W i U.val x = projectBranch ρ f E O W i U.val y ↔
      (B.ringData.places.meets i → (atlas.branch i).chart.vanishes
        ((atlas.branch i).chart.top (W i) (B.functions.rep W x) -
          (atlas.branch i).chart.top (W i) (B.functions.rep W y))) := by
  rw [B.functions.branch_eq_iff hW]
  simp only [Rows.volume_test,Chart.top_step]
  simp only [Chart.top,mul_sub]

theorem fields_eq [S.IsCoherent] (hW : 0 ≤ W) (i : ι)
    (x y : fieldSections ρ f (twisted E S W) U.val) :
    projectBranch ρ f E S W i U.val x = projectBranch ρ f E S W i U.val y ↔
      (B.ringData.places.meets i →
        (atlas.branch i).chart.vanishes
          ((atlas.branch i).chart.left (W i) (B.fields.rep W x) -
            (atlas.branch i).chart.left (W i) (B.fields.rep W y)) ∧
        (atlas.branch i).chart.vanishes
          ((atlas.branch i).chart.right (W i) (B.fields.rep W x) -
            (atlas.branch i).chart.right (W i) (B.fields.rep W y))) := by
  have sub (C : Chart P) (k : ℤ) (v w : H × H) :
      C.left k (v - w) = C.left k v - C.left k w ∧
      C.right k (v - w) = C.right k v - C.right k w := by
    constructor <;> simp only [Chart.left,Chart.right,Chart.coeff,Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [B.fields.branch_eq_iff hW]
  have h := sub (atlas.branch i).chart (W i) (B.fields.rep W x) (B.fields.rep W y)
  simp only [Rows.fields_test,Chart.regular_step,h.1,h.2]

theorem line_eq [L.IsCoherent] (hW : 0 ≤ W) (i : ι)
    (x y : fieldSections ρ f (twisted E L W) U.val) :
    projectBranch ρ f E L W i U.val x = projectBranch ρ f E L W i U.val y ↔
      (B.ringData.places.meets i → (atlas.branch i).chart.vanishes
        ((atlas.branch i).chart.scalar (W i) (B.line.rep W x) -
          (atlas.branch i).chart.scalar (W i) (B.line.rep W y))) := by
  rw [B.line.branch_eq_iff hW]
  simp only [Rows.line_test,Chart.scalar_step]
  simp only [Chart.scalar,mul_sub]

end FramedOpen

variable [F.IsCoherent] {B : AffineRingData E atlas U} {U' : X.affineOpens}
    {B' : AffineRingData E atlas U'} {c : AffineFrame ρ f B F r}
    {d : AffineFrame ρ f B' F r} {h : U'.val ≤ U.val}

theorem AffineFrame.missing (c : AffineFrame ρ f B F r)
    (hW : 0 ≤ W) (hi : ¬ B.places.meets i)
    (x : fieldSections ρ f (onComponent E F W i) U.val) : x = 0 := by
  obtain ⟨z,rfl⟩ := projectBranch_onto ρ f E F W i U x
  exact (c.branch_zero_iff hW i z).mpr fun e => (hi e).elim

theorem Compatible.branch_injective (e : Compatible h c d)
    (hW : 0 ≤ W) (hi : B.places.meets i → B'.places.meets i) :
    Function.Injective (restrict ρ f (onComponent E F W i) h) := by
  intro x y he
  obtain ⟨z,rfl⟩ := projectBranch_onto ρ f E F W i U x
  obtain ⟨w,rfl⟩ := projectBranch_onto ρ f E F W i U y
  rw [← restrict_branch,← restrict_branch,d.branch_eq_iff hW,e.twist,e.twist] at he
  exact (c.branch_eq_iff hW i z w).mpr fun v => he (hi v)

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.function_eq
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.fields_eq
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.line_eq
#print axioms QHD.StacksBridge.OpenCech.Compatible.branch_injective
