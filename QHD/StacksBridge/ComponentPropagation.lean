import QHD.StacksBridge.TwistSquare
import QHD.StacksBridge.SheafComponentSequence

/-! # Propagation by one effective component and its converse

A conormal comparison and a comparison at W determine a comparison at
W + Eⱼ. Conversely, when W = 0 the conormal comparison can be used twice
to recover the untwisted structure sheaf. -/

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

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

/-- Choose one of the rank-one frames already on the rational pair. -/
structure RankOne (F : X.Modules) (r : Rows P H) where
  left : AffineFrame ρ f C.left.ringData F r
  right : AffineFrame ρ f C.right.ringData F r
  overlap : AffineFrame ρ f C.overlap.ringData F r
  left_res : Compatible C.opens.l left overlap
  right_res : Compatible C.opens.r right overlap

def functionsFrame : C.RankOne O (Rows.volume P) :=
  ⟨C.left.functions,C.right.functions,C.overlap.functions,
    C.left_res.functions,C.right_res.functions⟩

def lineFrame : C.RankOne L (Rows.line P) :=
  ⟨C.left.line,C.right.line,C.overlap.line,C.left_res.line,C.right_res.line⟩

variable {C} {M : Intersection ι} {Y : ι → EmbeddedLine ρ f} {d : ICycle ι}

/-- A degree-one homogeneous chart on each of the two faces. -/
def Charts (C : RationalPair ρ f E O S L atlas) (Y : ι → EmbeddedLine ρ f) : Prop :=
  ∀ i, (Y i).InChart C.opens.U ∧ (Y i).InChart C.opens.V

variable [O.IsCoherent] [F.IsCoherent]

theorem RankOne.step (b : C.RankOne F r) (charts : C.Charts Y) (hW : 0 ≤ W)
    (q n : ℤ) (a₁ : onComponent E O (basisCycle j) i ≅ (Y i).push q) :
    Nonempty (onComponent E F W i ≅ (Y i).push n) ↔
      Nonempty (onComponent E F (bump W j) i ≅ (Y i).push (q+n)) := by
  letI := component_qc E F W i
  letI := component_qc E F (bump W j) i
  letI := (Y i).push_qc n
  letI := (Y i).push_qc (q+n)
  obtain ⟨hl,hr⟩ := charts i
  have ho := (Y i).smaller hl C.opens.l
  obtain ⟨u⟩ := AffineFrame.product_exists C.left.functions b.left hW i j
  obtain ⟨v⟩ := AffineFrame.product_exists C.right.functions b.right hW i j
  obtain ⟨w⟩ := AffineFrame.product_exists C.overlap.functions b.overlap hW i j
  constructor
  · rintro ⟨e⟩
    obtain ⟨l,sl⟩ := u.forward a₁ hW hl (n := n) (sectionsIso e C.opens.U)
    obtain ⟨r',sr⟩ := v.forward a₁ hW hr (n := n) (sectionsIso e C.opens.V)
    obtain ⟨t,st⟩ := w.forward a₁ hW ho (n := n) (sectionsIso e C.opens.over)
    refine C.opens.descend_iso C.affineOver l r' t ?_ ?_
    · apply (AffineFrame.BranchProduct.Square.natural_iff C.left_res.functions b.left_res
        hW hl sl st).mp
      exact fun x => (sectionsIso_res e C.opens.l x).symm
    · apply (AffineFrame.BranchProduct.Square.natural_iff C.right_res.functions b.right_res
        hW hr sr st).mp
      exact fun x => (sectionsIso_res e C.opens.r x).symm
  · rintro ⟨e⟩
    obtain ⟨l,sl⟩ := u.backward a₁ hW hl (n := n) (sectionsIso e C.opens.U)
    obtain ⟨r',sr⟩ := v.backward a₁ hW hr (n := n) (sectionsIso e C.opens.V)
    obtain ⟨t,st⟩ := w.backward a₁ hW ho (n := n) (sectionsIso e C.opens.over)
    refine C.opens.descend_iso C.affineOver l r' t ?_ ?_
    · apply (AffineFrame.BranchProduct.Square.natural_iff C.left_res.functions b.left_res
        hW hl sl st).mpr
      exact fun x => (sectionsIso_res e C.opens.l x).symm
    · apply (AffineFrame.BranchProduct.Square.natural_iff C.right_res.functions b.right_res
        hW hr sr st).mpr
      exact fun x => (sectionsIso_res e C.opens.r x).symm

/-- Only one-component multiples of O occur in these tests. -/
def SingleRestrictions (Y : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData)
    (M : Intersection ι) (O : X.Modules) : Prop :=
  ∀ i j, Nonempty (onComponent E O (basisCycle j) i ≅ (Y i).push (-M.entry i j))

theorem SingleRestrictions.origin (s : SingleRestrictions Y E M O) (charts : C.Charts Y)
    (i : ι) : Nonempty (onComponent E O 0 i ≅ (Y i).push 0) := by
  obtain ⟨e⟩ := s i i
  apply (C.functionsFrame.step charts (W := 0) le_rfl (-M.entry i i) 0 e).mpr
  rw [bump_eq_add_basis,zero_add,add_zero]
  exact ⟨e⟩

theorem row_bump (M : Intersection ι) (W : ICycle ι) (i j : ι) :
    M.irow (bump W j) i = M.irow W i + M.entry i j := by
  simp [Intersection.irow,bump,mul_add,Finset.sum_add_distrib,mul_ite]

theorem RankOne.propagate (b : C.RankOne F r) (charts : C.Charts Y)
    (s : SingleRestrictions Y E M O)
    (h : ∀ i, Nonempty (onComponent E F 0 i ≅ (Y i).push (d i))) :
    ComponentTwists Y E M F d := by
  intro W i hW
  refine induction_by_bumps
    (fun T => Nonempty (onComponent E F T i ≅ (Y i).push (d i - M.irow T i))) ?_ ?_ W hW
  · rw [CycleDimensions.irow_origin,sub_zero]
    exact h i
  · intro T j hT ih
    obtain ⟨e⟩ := s i j
    rw [row_bump,show d i - (M.irow T i + M.entry i j) =
        -M.entry i j + (d i - M.irow T i) by omega]
    exact (b.step charts hT (-M.entry i j) (d i - M.irow T i) e).mp ih

theorem SingleRestrictions.functions (s : SingleRestrictions Y E M O) (charts : C.Charts Y) :
    ComponentTwists Y E M O 0 :=
  C.functionsFrame.propagate charts s (d := 0) (s.origin charts)

theorem SingleRestrictions.line [L.IsCoherent] (s : SingleRestrictions Y E M O)
    (charts : C.Charts Y) (h : ∀ i, Nonempty (onComponent E L 0 i ≅ (Y i).push (d i))) :
    ComponentTwists Y E M L d :=
  C.lineFrame.propagate charts s h

end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.RankOne.step
#print axioms QHD.StacksBridge.OpenCech.RationalPair.SingleRestrictions.origin
#print axioms QHD.StacksBridge.OpenCech.RationalPair.RankOne.propagate
#print axioms QHD.StacksBridge.OpenCech.RationalPair.SingleRestrictions.functions
#print axioms QHD.StacksBridge.OpenCech.RationalPair.SingleRestrictions.line
