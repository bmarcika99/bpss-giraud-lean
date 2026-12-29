import QHD.StacksBridge.AxisTransition
import QHD.Log.AxisChange

/-! # The polynomial field on a projective component

The intersection ring is used only through the two restrictions of
functions, the quotient by the branch ideal and the changes of the
component equations. The field operator on the Laurent ring is derived.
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

/-- These are scalar data, independent of the twist and of the
logarithmic fields on the components. Each equation changes by a unit
whose restriction is a constant times the indicated Laurent monomial. -/
structure AxisOverlap (F : RationalPair ρ f E O S L atlas)
    [Algebra K Γ(X,F.opens.U)] [Algebra K Γ(X,F.opens.V)] (M : Intersection ι)
    (D : AxisPatch F.left) (D' : AxisPatch F.right)
    extends AxisTransition F D D' where
  ratio : ι → Γ(X,F.opens.over)
  changeEq : ∀ k, F.right.ringData.j (D'.x k) =
    F.left.ringData.j (D.x k) * F.overlap.ringData.j (ratio k)
  degree : ∀ i k, ∃ c : K, c ≠ 0 ∧ proj i (ratio k) = C c * T (-M.entry i k)

namespace AxisOverlap

variable (b : AxisOverlap F M D D')

include b

abbrev multiplier (k : ι) := F.overlap.ringData.j (b.ratio k)

theorem weight_change (W : ICycle ι) :
    D'.weight W = equationProduct b.multiplier W * D.weight W := by
  simp only [AxisPatch.weight,equationProduct,map_prod,map_pow,b.changeEq,mul_pow,
    Finset.prod_mul_distrib,multiplier]
  exact mul_comm _ _

variable [S.IsCoherent]

theorem compare {y : fieldH ρ f 0 (onComponent E S W i)}
    {v : Γ(S,F.opens.U)} {v' : Γ(S,F.opens.V)}
    (hW : 0 ≤ W) (h : D.Lift W i y v) (h' : D'.Lift W i y v') :
    (atlas.branch i).chart.Agrees (F.left.fields.matrix.eval v) (F.right.fields.matrix.eval v')
      (equationProduct b.multiplier W) := by
  obtain ⟨z,hz,ez⟩ := h
  obtain ⟨t,ht,et⟩ := h'
  have e : projectBranch ρ f E S W i F.opens.over (restrict ρ f _ F.opens.l z) =
      projectBranch ρ f E S W i F.opens.over (restrict ρ f _ F.opens.r t) := by
    rw [restrict_branch,restrict_branch,ez,et,atOpen_res,atOpen_res]
  have hv := (F.overlap.fields_eq hW i _ _).mp e (b.toAxisTransition.meets i)
  rw [F.left_res.fields.twist,F.right_res.fields.twist,hz,ht,b.weight_change] at hv
  exact (D.generator hW i).compare (atlas.det i) hv.1 hv.2

theorem overlap {y : fieldH ρ f 0 (onComponent E S W i)} {p r : Polynomial K}
    (hW : 0 ≤ W) (h : D.Reads W i y p r) :
    ConormalOverlap (-M.irow W i) (M.entry i i) p r := by
  obtain ⟨v,t,hv,ht,rfl,rfl⟩ := h
  obtain ⟨w,hw⟩ := D'.lift_exists W i y
  obtain ⟨s,hs⟩ := D'.log w i
  let V := F.left.fields.matrix.eval v
  let V' := F.right.fields.matrix.eval w
  let Q := b.toAxisTransition.quotient i
  let Z := (atlas.branch i).chart
  have hreg : Z.regular 0 V := F.left.regular_field v (.inl ⟨i,D.meets i⟩)
  have reg (x : Γ(X,F.opens.over)) :
      ∃ y, F.overlap.ringData.j y = P.action V (F.overlap.ringData.j x) := by
    have hh := F.overlap.action_regular (res S F.opens.l v) x
    rw [F.left_res.fields.all_sections] at hh
    exact hh
  have hx : P.action V (F.left.ringData.j (D.x i)) =
      F.left.ringData.j (D.x i) * F.left.ringData.j t := by
    unfold V
    rw [← D.action,ht,map_mul]
  have hx' : P.action V' (F.right.ringData.j (D'.x i)) =
      F.right.ringData.j (D'.x i) * F.right.ringData.j s := by
    unfold V'
    rw [← D'.action,hs,map_mul]
  choose c hc he using b.degree i
  have hr (k : ι) : Q.Represents (b.multiplier k) (C (c k) * T (-M.entry i k)) :=
    ⟨b.ratio k,rfl,he k⟩
  have hz : Q.Represents (F.left.ringData.j (D.axis i).z) (T 1) := by
    have a := b.toAxisTransition.from_left i (D.axis i).z
    rw [(D.axis i).coord,Polynomial.toLaurent_X] at a
    exact a
  have hz' : Q.Represents (F.right.ringData.j (D'.axis i).z) (T (-1)) := by
    have a := b.toAxisTransition.from_right i (D'.axis i).z
    rw [(D'.axis i).coord,Polynomial.toLaurent_X,invert_T] at a
    exact a
  have ha := b.toAxisTransition.from_left i (D.δ v (D.axis i).z)
  have ha' := b.toAxisTransition.from_right i (D'.δ w (D'.axis i).z)
  rw [D.action] at ha
  rw [D'.action] at ha'
  exact LaurentQuotient.overlap (atlas.det i) (atlas.branch i).adapted
    (b.compare hW hv hw) hreg reg (D.unit i)
    (F.overlap.ringData.normal.regular (b.ratio i) (.inl ⟨i,b.toAxisTransition.meets i⟩)) (b.changeEq i)
    (D'.regular i (D'.axis i).z) hx hx' (hc i) (hr i)
    (Q.product M i b.multiplier c hr hW) hz hz' ha
    (b.toAxisTransition.from_left i t) ha' (b.toAxisTransition.from_right i s)

theorem detect (hW : 0 ≤ W) {y : fieldH ρ f 0 (onComponent E S W i)}
    (h : D.Reads W i y 0 0) : y = 0 := by
  have hl : atOpen ρ f _ F.opens.U y = atOpen ρ f _ F.opens.U (0 : fieldH ρ f 0 (onComponent E S W i)) :=
    (h.zero hW).trans (map_zero (atOpen ρ f (onComponent E S W i) F.opens.U)).symm
  apply F.opens.joint hl
  apply F.right_res.fields.branch_injective (i := i) hW (fun _ => b.toAxisTransition.meets i)
  rw [atOpen_res,atOpen_res]
  exact (atOpen_res ρ f _ F.opens.l y).symm.trans
    ((congrArg (restrict ρ f _ F.opens.l) hl).trans (atOpen_res ρ f _ F.opens.l _))

variable [O.IsCoherent] [L.IsCoherent]

/-- Every effective twist receives field coordinates from the same
two charts. In particular this applies before the zero-residue block. -/
theorem field (m : F.Pairs) (hW : 0 ≤ W) (i : ι) :
    ∃ B : PolynomialField (fieldMap ρ f 0 (m.sequences W i hW).normal)
        (-M.irow W i) (M.entry i i), ∀ y, D.Reads W i y (B.A y) (B.B y) := by
  obtain ⟨p,r,hr⟩ := D.maps hW i
  refine ⟨⟨p,r,?_,?_,fun y => b.overlap hW (hr y)⟩,hr⟩
  · intro y hp hq
    have h := hr y
    rw [hp,hq] at h
    exact b.detect hW h
  · intro y
    let n := (m.sheafLayer hW i).normalH0
    exact (hr _).vertical hW n.left (atOpen ρ f _ F.opens.U y) (n.onLeft y)

end AxisOverlap
end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisOverlap.compare
#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisOverlap.overlap
#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisOverlap.field
