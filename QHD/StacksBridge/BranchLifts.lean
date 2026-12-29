import QHD.StacksBridge.SheafComponentSequence
import QHD.StacksBridge.UntwistedSymbols

/-! # Construct adapted pairs from two local lifting tests

On an affine chart of the component, lift a generator of the restricted
line and the unit of the normal summand. The dual determinant is computed
from the columns of the untwisted line. No component arrow is used here. -/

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


variable {M : Intersection ι} {Y : ι → EmbeddedLine ρ f}

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

structure Lifts (i : ι) : Prop where
  normal : ∃ n : Γ(twisted E S 0,U.val),
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.left 0 (B.fields.rep 0 n)) ∧
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.right 0 (B.fields.rep 0 n) - 1)
  tangent : ∀ y : Γ(twisted E L 0,U.val), ∃ x : Γ(twisted E S 0,U.val),
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.left 0 (B.fields.rep 0 x) -
      (atlas.branch i).chart.scalar 0 (B.line.rep 0 y))

variable [S.IsCoherent] [L.IsCoherent]

theorem pair_of_lifts (hi : B.ringData.places.meets i)
    (l : B.Lifts i) (h : Cyclic E L U i) : B.ringData.places.HasPair i := by
  obtain ⟨n,hl,hr⟩ := l.normal
  obtain ⟨g,hg⟩ := h
  obtain ⟨y,hy⟩ := branch_onto E L i U g
  obtain ⟨x,hx⟩ := l.tangent y
  refine B.line.matrix.pair_of_columns hi B.ringData.normal.scalar
    (B.fields.rep 0 x) (B.fields.rep 0 n) ((B.fields.range_iff le_rfl _).mp ⟨x,rfl⟩)
    ((B.fields.range_iff le_rfl _).mp ⟨n,rfl⟩) hl hr ?_
  intro k
  obtain ⟨z,hz⟩ := at_zero_onto E L U (B.line.matrix.col k)
  obtain ⟨c,hc⟩ := hg ((toBranch E L i).app U.val z)
  have he : B.line.rep 0 z = B.line.matrix.vec k := by
    change B.line.matrix.eval ((cycleTwistι (integralCycleIdeal E 0) L).app U.val z) = _
    rw [hz,B.line.matrix.eval_col]
  have eq : (toBranch E L i).app U.val (c • y) = (toBranch E L i).app U.val z := by
    rw [Scheme.Modules.Hom.app_smul,hy,hc]
  have hzy := (B.line_eq (W := 0) le_rfl i (c • y) z).mp eq hi
  refine ⟨c,?_⟩
  rw [← he]
  refine Chart.vanishes_chain ?_ hzy
  have hc' : B.ringData.j c ∈ (atlas.branch i).chart.R :=
    B.ringData.normal.regular c (.inl ⟨i,hi⟩)
  apply Chart.vanishes_of_eq (hx.mul hc')
  rw [B.line.rep_smul_ring,smul_eq_mul]
  change B.ringData.j c * (atlas.branch i).chart.left 0 (B.fields.rep 0 x) -
    (atlas.branch i).chart.scalar 0 (B.ringData.j c * B.line.rep 0 y) = _
  unfold Chart.scalar
  ring

end FramedOpen

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

structure LocalLifts (Y : ι → EmbeddedLine ρ f) : Prop where
  left : ∀ i, C.left.ringData.places.meets i →
    (Y i).InChart C.opens.U ∧ C.left.Lifts i
  right : ∀ i, C.right.ringData.places.meets i →
    (Y i).InChart C.opens.V ∧ C.right.Lifts i
  ordinary : C.overlap.ringData.places.other ⊆ C.left.ringData.places.other ∨
    C.overlap.ringData.places.other ⊆ C.right.ringData.places.other

private theorem shrink {B B' : Places atlas}
    (m : ∀ k, B'.meets k → B.meets k) (o : B'.other ⊆ B.other)
    (p : B.HasPair i) : B'.HasPair i := by
  obtain ⟨g,hg,e⟩ := p
  refine ⟨g,?_,fun hi => e (m i hi)⟩
  rintro (k|D)
  · exact hg (.inl ⟨k.val,m _ k.property⟩)
  · exact hg (.inr ⟨D.val,o D.property⟩)

variable {C} [S.IsCoherent] [L.IsCoherent]

theorem LocalLifts.pairs (a : C.LocalLifts Y)
    (l : ComponentTwists Y E M L (logDegree M)) : C.Pairs := by
  have lft (i : ι) : C.left.ringData.places.HasPair i := by
    by_cases h : C.left.ringData.places.meets i
    · obtain ⟨u,t⟩ := a.left i h
      exact C.left.pair_of_lifts h t (l.cyclic_on _ i u)
    · exact Places.missing h
  have rgt (i : ι) : C.right.ringData.places.HasPair i := by
    by_cases h : C.right.ringData.places.meets i
    · obtain ⟨u,t⟩ := a.right i h
      exact C.right.pair_of_lifts h t (l.cyclic_on _ i u)
    · exact Places.missing h
  refine ⟨lft,rgt,?_⟩
  intro i
  rcases a.ordinary with h|h
  · exact shrink (meets_of_le (B := C.left.ringData)
      (B' := C.overlap.ringData) C.opens.l) h (lft i)
  · exact shrink (meets_of_le (B := C.right.ringData)
      (B' := C.overlap.ringData) C.opens.r) h (rgt i)

end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.pair_of_lifts
#print axioms QHD.StacksBridge.OpenCech.RationalPair.LocalLifts.pairs
