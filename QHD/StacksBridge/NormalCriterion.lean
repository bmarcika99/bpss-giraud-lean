import QHD.Log.PrimitiveNormal
import QHD.StacksBridge.BranchLifts

/-! # A finite normal test in place of arbitrary tangent lifts

The normal witness is an ordinary untwisted affine section. The dual
functional is checked on the finite family of columns in the existing
field frame. The line sheaf only enters when applying the resulting
tangent lift to an actual section. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {r : Rows P H} {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    {i j : ι}

namespace FramedOpen

variable (D : FramedOpen ρ f E O S L atlas U)

/-- An affine normal section whose class admits a dual taking value one.
All residue equations are at the single component i. -/
def PrimitiveNormal (i : ι) : Prop :=
  ∃ (n : Γ(S,U.val)) (l : (H × H) →ₗ[H] H),
    D.fields.matrix.OnColumns l ∧
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.left 0 (D.fields.matrix.eval n)) ∧
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.right 0 (D.fields.matrix.eval n) - 1) ∧
    (atlas.branch i).chart.vanishes (l (D.fields.matrix.eval n) - 1)

variable [S.IsCoherent] [L.IsCoherent]

theorem lifts_of_primitive (hi : D.ringData.places.meets i)
    (h : D.PrimitiveNormal i) : D.Lifts i := by
  obtain ⟨n,l,hl,h₁,h₂,hu⟩ := h
  constructor
  · obtain ⟨x,hx⟩ := at_zero_onto E S U n
    have e : D.fields.rep 0 x = D.fields.matrix.eval n := congrArg D.fields.matrix.eval hx
    refine ⟨x,?_⟩
    rw [e]
    exact ⟨h₁,h₂⟩
  · intro y
    have hy := (D.line.range_iff (W := 0) le_rfl _).mp ⟨y,rfl⟩
    obtain ⟨x,hx⟩ := (D.fields.range_iff (W := 0) le_rfl _).mpr
      (hl.contract D.ringData.normal.scalar hy)
    refine ⟨x,?_⟩
    rw [hx]
    have hz : (atlas.branch i).chart.scalar 0 (D.line.rep 0 y) ∈ (atlas.branch i).chart.R :=
      (Rows.line_test _ _ _).mp (D.line.at_meeting (W := 0) le_rfl y i hi)
    exact (hl.integral D.ringData.normal.scalar (.inl ⟨i,hi⟩)).tangent
      (atlas.det i) h₁ h₂ hu hz

theorem primitive_of_pair (hi : D.ringData.places.meets i)
    (p : D.ringData.places.HasPair i) : D.PrimitiveNormal i := by
  obtain ⟨g,hg,e⟩ := p
  obtain ⟨l,hl,el⟩ := D.fields.matrix.dual_of_pair D.ringData.normal.scalar hg
  have hn : D.ringData.places.fits (Rows.fields P) 0 g.n := by
    intro t b
    rw [Places.factor_zero,one_mul]
    cases b
    · exact (hg t).normal.2
    · exact (hg t).normal.1
  obtain ⟨x,hx⟩ := (D.fields.range_iff (W := 0) le_rfl _).mpr hn
  let n := (cycleTwistι (integralCycleIdeal E 0) S).app U.val x
  have he : D.fields.matrix.eval n = g.n := hx
  refine ⟨n,l,hl,?_⟩
  rw [he,el]
  exact ⟨(e hi).left,(e hi).right,(e hi).unit⟩

theorem primitive_iff_lifts (hi : D.ringData.places.meets i) (h : Cyclic E L U i) :
    D.PrimitiveNormal i ↔ D.Lifts i :=
  ⟨D.lifts_of_primitive hi,fun e => D.primitive_of_pair hi (D.pair_of_lifts hi e h)⟩

end FramedOpen

namespace RationalPair

variable {C : RationalPair ρ f E O S L atlas} {Y : ι → EmbeddedLine ρ f}
    {M : Intersection ι}

structure NormalTests (C : RationalPair ρ f E O S L atlas) (Y : ι → EmbeddedLine ρ f) : Prop where
  left : ∀ i, C.left.ringData.places.meets i →
    (Y i).InChart C.opens.U ∧ C.left.PrimitiveNormal i
  right : ∀ i, C.right.ringData.places.meets i →
    (Y i).InChart C.opens.V ∧ C.right.PrimitiveNormal i
  ordinary : C.overlap.ringData.places.other ⊆ C.left.ringData.places.other ∨
    C.overlap.ringData.places.other ⊆ C.right.ringData.places.other

variable [S.IsCoherent] [L.IsCoherent]

theorem NormalTests.lifts (h : C.NormalTests Y) : C.LocalLifts Y where
  left i hi := ⟨(h.left i hi).1,C.left.lifts_of_primitive hi (h.left i hi).2⟩
  right i hi := ⟨(h.right i hi).1,C.right.lifts_of_primitive hi (h.right i hi).2⟩
  ordinary := h.ordinary

theorem LocalLifts.normalTests (h : C.LocalLifts Y)
    (l : ComponentTwists Y E M L (logDegree M)) : C.NormalTests Y where
  left i hi := ⟨(h.left i hi).1,C.left.primitive_of_pair hi ((h.pairs l).left i)⟩
  right i hi := ⟨(h.right i hi).1,C.right.primitive_of_pair hi ((h.pairs l).right i)⟩
  ordinary := h.ordinary

end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.primitive_iff_lifts
#print axioms QHD.StacksBridge.OpenCech.RationalPair.NormalTests.lifts
#print axioms QHD.StacksBridge.OpenCech.RationalPair.LocalLifts.normalTests
