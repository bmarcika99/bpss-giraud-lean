import QHD.Log.AxisPoints
import QHD.StacksBridge.AxisJets
import QHD.StacksBridge.TransitionDegree

/-! # Constructing the entire crossing input

Use a pair of line charts with all nodes in the first chart. All
twists use the same equations. Neither an operator nor an equality on
a space of fields is part of the additional chart data.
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

attribute [local instance] normalSum_qc

namespace RationalPair.AxisOverlap

open LaurentPolynomial
variable {F : RationalPair ρ f E O S L atlas}
    [Algebra K Γ(X,F.opens.U)] [Algebra K Γ(X,F.opens.V)]
    {D : AxisPatch F.left} {D' : AxisPatch F.right}

theorem on_edge (b : AxisOverlap F M D D') (h : M.entry i j = 1) :
    AtInfinity 1 ((D.axis i).proj (D.x j)) := by
  obtain ⟨c,hc,he⟩ := b.degree i j
  rw [h] at he
  have hr : (b.toAxisTransition.quotient i).Represents (b.multiplier j) (C c * T (-1)) :=
    ⟨b.ratio j,rfl,he⟩
  apply degree_one (q := (D'.axis i).proj (D'.x j)) hc
  apply (b.toAxisTransition.from_right i (D'.x j)).equal
    ((b.toAxisTransition.from_left i (D.x j)).mul hr)
  rw [b.changeEq, multiplier, sub_self]
  exact ⟨0,(atlas.branch i).chart.R.zero_mem,(mul_zero _).symm⟩

end RationalPair.AxisOverlap

theorem AxisPatch.nonunit [Algebra K Γ(X,U.val)] {B : FramedOpen ρ f E O S L atlas U}
    (D : AxisPatch B) (h : (E i).ideal U ⊔ (E j).ideal U ≠ ⊤) :
    ¬ IsUnit ((D.axis i).proj (D.x j)) := by
  intro hu
  obtain ⟨q,hq⟩ := isUnit_iff_dvd_one.mp hu
  obtain ⟨t,ht⟩ := (D.axis i).onto q
  apply h
  apply (Ideal.eq_top_iff_one _).mpr
  have hm : 1 - D.x j * t ∈ (E i).ideal U := by
    rw [D.equation,← (D.axis i).kernel,map_sub,map_one,map_mul,ht,← hq,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,hm,D.x j * t,(D.equation j _).mpr (dvd_mul_right _ _),
    sub_add_cancel _ _⟩

namespace SNCFrames

variable [CharZero K] {T : X.Modules} {Y : ι → EmbeddedLine ρ f}
    {d : PowerData K H M} {Z : ParameterAtlas d} {V : Cover X}
    [leftAlg : Algebra K Γ(X,V.U)] [rightAlg : Algebra K Γ(X,V.V)] [T.IsQuasicoherent]
    {D : NormalEquations Y M T V} {G : SNCFrames D E O L Z}

-- Reuse the original algebra structures, with the type expected by the
-- rational-pair API. Do not change the reducibility of imported definitions.
private abbrev coverLeftAlgebra (G : SNCFrames D E O L Z) :
    Algebra K Γ(X,G.cover.opens.U) := leftAlg

private abbrev coverRightAlgebra (G : SNCFrames D E O L Z) :
    Algebra K Γ(X,G.cover.opens.V) := rightAlg

structure Axes (G : SNCFrames D E O L Z) where
  left : AxisFunctions G.left D.left.x
  right : AxisFunctions G.right D.right.x
  marks : AxisMarks M D.left left.axis
  overlap :
    letI : Algebra K Γ(X,G.cover.opens.U) := coverLeftAlgebra G
    letI : Algebra K Γ(X,G.cover.opens.V) := coverRightAlgebra G
    RationalPair.AxisOverlap G.cover M
      (G.left_eq.patch D.left_exact left) (G.right_eq.patch D.right_exact right)

/-- The extra hypotheses on functions. In particular no exponents are
specified for the changes of the component equations. -/
structure LineAtlas (G : SNCFrames D E O L Z) where
  left : AxisFunctions G.left D.left.x
  right : AxisFunctions G.right D.right.x
  crossings : ∀ i j, M.Adjacent i j →
    (E i).ideal ⟨V.U,V.affineU⟩ ⊔ (E j).ideal ⟨V.U,V.affineU⟩ ≠ ⊤
  transition :
    letI : Algebra K Γ(X,G.cover.opens.U) := coverLeftAlgebra G
    letI : Algebra K Γ(X,G.cover.opens.V) := coverRightAlgebra G
    RationalPair.AxisTransition G.cover
      (G.left_eq.patch D.left_exact left) (G.right_eq.patch D.right_exact right)

def LineAtlas.axes [O.IsCoherent] (b : G.LineAtlas)
    (o : ProjectiveLineRestrictions ρ f E M O 0)
    (neg : ∀ i, M.entry i i ≤ -2)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) : G.Axes := by
  letI : Algebra K Γ(X,G.cover.opens.U) := coverLeftAlgebra G
  letI : Algebra K Γ(X,G.cover.opens.V) := coverRightAlgebra G
  let r := Classical.choice
    (RationalPair.AxisTransition.toOverlap (F := G.cover) b.transition o neg simple)
  let chart := G.left_eq.patch D.left_exact b.left
  have degree (i j : ι) (e : M.Adjacent i j) :
      AtInfinity 1 ((b.left.axis i).proj (D.left.x j)) := by
    have h : M.entry i j = 1 := by
      simpa only [Intersection.offWeight,if_neg e.1] using simple i j e
    exact RationalPair.AxisOverlap.on_edge (F := G.cover) r h
  have marks := AxisMarks.exists_of_degree M D.left b.left.axis D.left_snc degree
    (fun i j e => chart.nonunit (b.crossings i j e))
  exact ⟨b.left,b.right,Classical.choice marks,r⟩

namespace Axes

variable (b : G.Axes)

abbrev patch : AxisPatch G.left := G.left_eq.patch D.left_exact b.left

variable [D.presentation.logSheaf.IsCoherent]

theorem branch (hW : 0 ≤ W) (e : M.Adjacent i j)
    (u : Γ(twisted E D.presentation.logSheaf W,V.U) → ι → Γ(X,V.U))
    (hu : b.patch.Coefficients W i j u) (c : Kˣ)
    (hc : (c : K) = b.marks.pt i j (outsideProduct D.left.x W i j))
    {p q : fieldH ρ f 0 (onComponent E D.presentation.logSheaf W i) →ₗ[K] Polynomial K}
    (h : ∀ y, b.patch.Reads W i y (p y) (q y)) :
    Forest.BranchJets ρ f E D.presentation.logSheaf W i j (b.marks.mark i j)
      c p q ⟨V.U,V.affineU⟩ (fun z k => b.marks.pt i j (u z k)) :=
  AxisPatch.jets hW hu (b.marks.mark i j) c (b.marks.second i j e)
    ((b.left.axis i).simple D.left_snc e.1.symm (b.marks.second i j e)) hc h

variable [O.IsCoherent] [L.IsCoherent]

theorem origin (m : G.cover.Pairs) (i : ι) :
    ∃ B : PolynomialField (fieldMap ρ f 0 (m.sequences 0 i le_rfl).normal) 0 (M.entry i i),
      ∀ y, b.patch.Reads 0 i y (B.A y) (B.B y) := by
  letI : Algebra K Γ(X,G.cover.opens.U) := coverLeftAlgebra G
  letI : Algebra K Γ(X,G.cover.opens.V) := coverRightAlgebra G
  have h := RationalPair.AxisOverlap.field (F := G.cover) (W := (0 : ICycle ι))
    b.overlap m le_rfl i
  rw [CycleDimensions.irow_origin,neg_zero] at h
  exact h

theorem construct (m : G.cover.Pairs) (z : RCycle ι) :
    ∃ F : FieldCharts ρ f M z m.sequences, F.JetChecks G ∧
      (∀ i y, b.patch.Reads 0 i y ((F.core i).A y) ((F.core i).B y)) ∧
      ∀ (i : ZeroVertex M z) y, b.patch.Reads (beforeZeros M z) i.val y
        ((F.twist i).A y) ((F.twist i).B y) := by
  let W := beforeZeros M z
  have hw : 0 ≤ W := beforeZeros_nonneg M z
  let core := fun i : ι => Classical.choose (b.origin m i)
  have hcore (i : ι) : ∀ y, b.patch.Reads 0 i y ((core i).A y) ((core i).B y) :=
    Classical.choose_spec (b.origin m i)
  letI : Algebra K Γ(X,G.cover.opens.U) := coverLeftAlgebra G
  letI : Algebra K Γ(X,G.cover.opens.V) := coverRightAlgebra G
  have ht (i : ZeroVertex M z) :
      ∃ B : PolynomialField (fieldMap ρ f 0 (m.sequences W i.val hw).normal)
          (-M.irow W i.val) (M.entry i.val i.val),
        ∀ y, b.patch.Reads W i.val y (B.A y) (B.B y) :=
    RationalPair.AxisOverlap.field (F := G.cover) (W := W) b.overlap m hw i.val
  let twist := fun i : ZeroVertex M z => Classical.choose (ht i)
  have htwist (i : ZeroVertex M z) :
      ∀ y, b.patch.Reads W i.val y ((twist i).A y) ((twist i).B y) :=
    Classical.choose_spec (ht i)
  let F : FieldCharts ρ f M z m.sequences :=
    { mark := b.marks.mark
      distinct := b.marks.distinct D.left_snc
      scale := b.marks.scale D.left_snc W
      core := core
      twist := twist }
  refine ⟨F,?_,hcore,htwist⟩
  constructor
  · intro i j e
    refine Or.inl ⟨b.left.meets i,b.left.meets j,b.marks.pt i j,b.marks.first i j,
      b.marks.second i j e,?_⟩
    intro u hu
    have hu' : b.patch.Coefficients 0 i j u := hu
    have h1 (k l : ι) : ((1 : Kˣ) : K) = b.marks.pt k l (outsideProduct D.left.x 0 k l) := by
      simp [outsideProduct]
    refine ⟨b.branch le_rfl e u hu' 1 (h1 i j) (hcore i),?_⟩
    have h := b.branch le_rfl (M.adjacent_symm e) u hu'.swap 1 (h1 j i) (hcore j)
    have he : b.marks.pt j i = b.marks.pt i j := (b.marks.same i j e).symm
    rw [he] at h
    exact h
  · intro i j e
    refine Or.inl ⟨b.left.meets i.val,b.left.meets j,b.marks.pt i.val j,
      b.marks.first i.val j,b.marks.second i.val j e,?_⟩
    intro u hu
    have hu' : b.patch.Coefficients W i.val j u := hu
    refine ⟨b.branch hw e u hu' _ (b.marks.scale_eq D.left_snc W i.val j e) (htwist i),?_⟩
    intro hj
    have h := b.branch hw (M.adjacent_symm e) u hu'.swap _
      (b.marks.scale_eq D.left_snc W j i.val (M.adjacent_symm e)) (htwist ⟨j,hj⟩)
    have he : b.marks.pt j i.val = b.marks.pt i.val j := (b.marks.same i.val j e).symm
    rw [he] at h
    exact h

/-- A simultaneous choice for both the core and the zero block. -/
def fields (m : G.cover.Pairs) (z : RCycle ι) : FieldCharts ρ f M z m.sequences :=
  Classical.choose (b.construct m z)

theorem jets (m : G.cover.Pairs) (z : RCycle ι) : (b.fields m z).JetChecks G :=
  (Classical.choose_spec (b.construct m z)).1

end Axes
end SNCFrames
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisOverlap.on_edge
#print axioms QHD.StacksBridge.OpenCech.AxisPatch.nonunit
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.LineAtlas.axes
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.Axes.origin
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.Axes.construct
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.Axes.fields
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.Axes.jets
