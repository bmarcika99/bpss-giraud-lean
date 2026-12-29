import QHD.StacksBridge.BranchVisibility

/-! # Rational representatives on the resolution

The intersection tests equality of rational representatives. Existence
of a global section is equivalent to membership in both affine ranges.
For top forms these ranges are computed by the divisorial tests. -/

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

variable {B : AffineRingData E atlas U} {U' : X.affineOpens}
    {B' : AffineRingData E atlas U'} {c : AffineFrame ρ f B F r}
    {d : AffineFrame ρ f B' F r} {h : U'.val ≤ U.val}

def AffineFrame.globalRep (c : AffineFrame ρ f B F r) (W : ICycle ι) :
    fieldH ρ f 0 (twisted E F W) →ₗ[K] V :=
  (c.rep W).comp (atOpen ρ f (twisted E F W) U.val)

theorem Compatible.global_eq (e : Compatible h c d)
    (x : fieldH ρ f 0 (twisted E F W)) :
    c.globalRep W x = d.globalRep W x := by
  have he := e.twist W (atOpen ρ f (twisted E F W) U.val x)
  rw [atOpen_res] at he
  exact he.symm

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

theorem common_one (x : fieldH ρ f 0 (twisted E S W)) :
    C.left.fields.globalRep W x = C.right.fields.globalRep W x :=
  (C.left_res.fields.global_eq x).trans (C.right_res.fields.global_eq x).symm

theorem common_two (x : fieldH ρ f 0 (twisted E O W)) :
    C.left.functions.globalRep W x = C.right.functions.globalRep W x :=
  (C.left_res.functions.global_eq x).trans (C.right_res.functions.global_eq x).symm

theorem detect_one (W : ICycle ι) : Function.Injective (C.left.fields.globalRep W) := by
  intro x y he
  apply C.opens.joint
  · exact C.left.fields.inj W he
  · exact C.right.fields.inj W ((C.common_one x).symm.trans (he.trans (C.common_one y)))

theorem detect_two (W : ICycle ι) : Function.Injective (C.left.functions.globalRep W) := by
  intro x y he
  apply C.opens.joint
  · exact C.left.functions.inj W he
  · exact C.right.functions.inj W ((C.common_two x).symm.trans (he.trans (C.common_two y)))

variable [O.IsCoherent] [S.IsCoherent]

theorem two_range (hW : 0 ≤ W) (z : H) :
    (∃ x, C.left.functions.globalRep W x = z) ↔
      C.left.ringData.places.fits (Rows.volume P) W z ∧
      C.right.ringData.places.fits (Rows.volume P) W z := by
  rw [← C.left.functions.range_iff hW,← C.right.functions.range_iff hW]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨atOpen ρ f _ C.opens.U x,rfl⟩,⟨atOpen ρ f _ C.opens.V x,(C.common_two x).symm⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have he : restrict ρ f (twisted E O W) C.opens.l u =
        restrict ρ f (twisted E O W) C.opens.r v := by
      apply C.overlap.functions.inj W
      rw [C.left_res.functions.twist,C.right_res.functions.twist,hu,hv]
    obtain ⟨x,hx,_⟩ := C.opens.descend (ρ := ρ) (f := f) u v he
    exact ⟨x,(congrArg (C.left.functions.rep W) hx).trans hu⟩

theorem one_range (hW : 0 ≤ W) (z : H × H) :
    (∃ x, C.left.fields.globalRep W x = z) ↔
      C.left.ringData.places.fits (Rows.fields P) W z ∧
      C.right.ringData.places.fits (Rows.fields P) W z := by
  rw [← C.left.fields.range_iff hW,← C.right.fields.range_iff hW]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨atOpen ρ f _ C.opens.U x,rfl⟩,⟨atOpen ρ f _ C.opens.V x,(C.common_one x).symm⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    have he : restrict ρ f (twisted E S W) C.opens.l u =
        restrict ρ f (twisted E S W) C.opens.r v := by
      apply C.overlap.fields.inj W
      rw [C.left_res.fields.twist,C.right_res.fields.twist,hu,hv]
    obtain ⟨x,hx,_⟩ := C.opens.descend (ρ := ρ) (f := f) u v he
    exact ⟨x,(congrArg (C.left.fields.rep W) hx).trans hu⟩

/-- All ordinary charts in the atlas are among the charts tested on
one of the opens. The reverse inclusions belong to Places. -/
def Exhausts : Prop :=
  atlas.ordinary ⊆ C.left.ringData.places.other ∪ C.right.ringData.places.other

theorem extend_two (hW : 0 ≤ W) (z : H)
    (e : ∀ i, (atlas.branch i).chart.top (W i) z ∈ (atlas.branch i).R)
    (o : ∀ D ∈ atlas.ordinary, D.top 0 z ∈ D.R) :
    ∃ x, C.left.functions.globalRep W x = z := by
  have h (T : Places atlas) : T.fits (Rows.volume P) W z :=
    (T.fits_iff _ _ _).mpr ⟨fun j _ => (Rows.volume_test _ _ _).mpr (e j),
      fun D hD => (Rows.volume_test _ _ _).mpr (o D (T.ordinary hD))⟩
  exact (C.two_range hW z).mpr ⟨h _,h _⟩

def globalSections (v : ∀ i, C.Visible i) (o : C.Exhausts) (hW : 0 ≤ W) :
    QHD.Log.Sections atlas W (fieldH ρ f 0 (twisted E S W))
      (fieldH ρ f 0 (twisted E O W)) where
  one := C.left.fields.globalRep W
  two := C.left.functions.globalRep W
  detect := C.detect_two W
  exceptional x j := by
    obtain ⟨u,w⟩ := (C.one_range hW (C.left.fields.globalRep W x)).mp ⟨x,rfl⟩
    apply (Rows.fields_test _ _ _).mp
    rcases (v j).cover with hj | hj
    · exact ((C.left.ringData.places.fits_iff _ _ _).mp u).1 j hj
    · exact ((C.right.ringData.places.fits_iff _ _ _).mp w).1 j hj
  elsewhere x D hD := by
    obtain ⟨u,w⟩ := (C.one_range hW (C.left.fields.globalRep W x)).mp ⟨x,rfl⟩
    apply (Rows.fields_test _ _ _).mp
    rcases o hD with h | h
    · exact ((C.left.ringData.places.fits_iff _ _ _).mp u).2 D h
    · exact ((C.right.ringData.places.fits_iff _ _ _).mp w).2 D h
  extend := C.extend_two hW

end RationalPair

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.one_range
#print axioms QHD.StacksBridge.OpenCech.RationalPair.two_range
#print axioms QHD.StacksBridge.OpenCech.RationalPair.globalSections
