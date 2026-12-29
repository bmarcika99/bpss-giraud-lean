import QHD.StacksBridge.AffineLineGenerator

/-! # One frame on each open gives every component symbol

The overlap inherits the pair from an ambient open. No matching of
chosen generators of the line on the two opens is needed. The maps of
the Čech complex still come from the original sheaf restrictions. -/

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
    {J : Type} {B : J → Places atlas} {i : ι}

namespace Representation
variable (l : Representation B W (Rows.line P))
    (s : Representation B W (Rows.fields P)) (o : Representation B W (Rows.volume P))

theorem complete_flags : (flags l s o).Complete where
  awayO x j C h := (Rows.volume_test _ _ _).mp (o.away x j C h)
  extendL y h g := l.extend y (fun j k hk => (Rows.line_test _ _ _).mpr (h j k hk))
    (fun j C hC => (Rows.line_test _ _ _).mpr (g j C hC))

theorem coordinates (p : ∀ j, (B j).HasPair i) (hD : 0 ≤ D) :
    Nonempty ((flags l s o).Coordinates D i) := by
  choose g hg using p
  let G : (flags l s o).BranchFrame i :=
    { pair := g
      regular := fun j k hk => (hg j).1 (.inl ⟨k,hk⟩)
      away := fun j C hC => (hg j).1 (.inr ⟨C,hC⟩)
      adapted := fun j => (hg j).2 }
  exact G.coordinates (complete_flags l s o) hD

end Representation

variable {M : Intersection ι} {t : ComponentSequences E O S L}
    {Y : ι → EmbeddedLine ρ f}

def FramedOpen.BranchData (F : FramedOpen ρ f E O S L atlas U)
    (Y : ι → EmbeddedLine ρ f) (t : ComponentSequences E O S L) : Prop :=
  ∀ i, F.ringData.places.meets i → (Y i).InChart U.val ∧ F.Agreement t i

/-- Either ambient open may be used for the ordinary places of the
intersection. The exceptional places are controlled by actual support. -/
structure RationalPair.BranchData (C : RationalPair ρ f E O S L atlas)
    (Y : ι → EmbeddedLine ρ f) (t : ComponentSequences E O S L) : Prop where
  left : C.left.BranchData Y t
  right : C.right.BranchData Y t
  ordinary : C.overlap.ringData.places.other ⊆ C.left.ringData.places.other ∨
    C.overlap.ringData.places.other ⊆ C.right.ringData.places.other

private theorem restrict_pair {B B' : Places atlas}
    (m : ∀ k, B'.meets k → B.meets k) (o : B'.other ⊆ B.other)
    (p : B.HasPair i) : B'.HasPair i := by
  obtain ⟨g,hg,e⟩ := p
  refine ⟨g,?_,fun hi => e (m i hi)⟩
  rintro (k|C)
  · exact hg (.inl ⟨k.val,m _ k.property⟩)
  · exact hg (.inr ⟨C.val,o C.property⟩)

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem FramedOpen.BranchData.pairs {F : FramedOpen ρ f E O S L atlas U}
    (a : F.BranchData Y t) (l : ComponentTwists Y E M L (logDegree M)) (i : ι) :
    F.ringData.places.HasPair i := by
  by_cases hi : F.ringData.places.meets i
  · obtain ⟨hc,ha⟩ := a i hi
    exact F.pair ha (l.cyclic_on U i hc) hi
  · exact Places.missing hi

namespace RationalPair.BranchData
variable {C : RationalPair ρ f E O S L atlas}

theorem intersection (a : C.BranchData Y t) (l : ComponentTwists Y E M L (logDegree M))
    (i : ι) : C.overlap.ringData.places.HasPair i := by
  rcases a.ordinary with h|h
  · exact restrict_pair (meets_of_le (B := C.left.ringData)
      (B' := C.overlap.ringData) C.opens.l) h (a.left.pairs l i)
  · exact restrict_pair (meets_of_le (B := C.right.ringData)
      (B' := C.overlap.ringData) C.opens.r) h (a.right.pairs l i)

theorem layers (a : C.BranchData Y t) (l : ComponentTwists Y E M L (logDegree M))
    (hW : 0 ≤ W) : C.LayerCharts hW where
  pair D i hD := by
    unfold RationalPair.source
    refine Representation.coordinates (i := i) _ _ _ ?_ hD
    intro b
    cases b
    · exact a.right.pairs l i
    · exact a.left.pairs l i
  overlapCoordinates D i hD := by
    unfold RationalPair.target
    refine Representation.coordinates (i := i) _ _ _ ?_ hD
    intro _
    exact a.intersection l i

end RationalPair.BranchData
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Representation.coordinates
#print axioms QHD.StacksBridge.OpenCech.RationalPair.BranchData.layers
