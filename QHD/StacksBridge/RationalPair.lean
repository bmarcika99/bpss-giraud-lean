import QHD.StacksBridge.AffineFrameFlags
import QHD.Log.TwoOpenFlags
import QHD.Log.VolumeFrame

/-! # The restriction faces of an affine pair

Compatibility of the untwisted generic-fibre maps with the two inclusions
suffices. Naturality of the subsheaf inclusion gives all other twists. -/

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
    {U' : X.affineOpens}

structure FramedOpen (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (O S L : X.Modules) (atlas : Atlas P a)
    (U : X.affineOpens) where
  ringData : AffineRingData E atlas U
  line : AffineFrame ρ f ringData L (Rows.line P)
  fields : AffineFrame ρ f ringData S (Rows.fields P)
  unit : Γ(O,U.val) ≃ₗ[Γ(X,U.val)] Γ(X,U.val)

def FramedOpen.functions (C : FramedOpen ρ f E O S L atlas U) :
    AffineFrame ρ f C.ringData O (Rows.volume P) where
  matrix := C.ringData.places.volumeFrame C.ringData.j C.unit
  constants := C.line.constants

/-- Only ring compatibility and the finitely many columns are checked. -/
structure Compatible {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    (h : U'.val ≤ U.val) (c : AffineFrame ρ f B F r) (d : AffineFrame ρ f B' F r) : Prop where
  ring_res : ∀ s : Γ(X,U.val), B'.j (X.presheaf.map (homOfLE h).op s) = B.j s
  columns : ∀ t, d.matrix.eval (res F h (c.matrix.col t)) = c.matrix.vec t

theorem Compatible.all_sections {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    {h : U'.val ≤ U.val} {c : AffineFrame ρ f B F r} {d : AffineFrame ρ f B' F r}
    (e : Compatible h c d) (x : Γ(F,U.val)) :
    d.matrix.eval (res F h x) = c.matrix.eval x := by
  have term (t : Fin c.matrix.size) :
      d.matrix.eval (res F h (c.matrix.coeff t x • c.matrix.col t)) =
        B.j (c.matrix.coeff t x) • c.matrix.vec t := by
    have hr : res F h (c.matrix.coeff t x • c.matrix.col t) =
        X.presheaf.map (homOfLE h).op (c.matrix.coeff t x) • res F h (c.matrix.col t) := by
      unfold res
      rw [Scheme.Modules.map_smul]
    rw [hr,d.matrix.eval_smul,e.ring_res,e.columns]
  calc
    _ = d.matrix.eval (res F h (∑ t, c.matrix.coeff t x • c.matrix.col t)) := by
      rw [c.matrix.reconstruct]
    _ = ∑ t, B.j (c.matrix.coeff t x) • c.matrix.vec t := by
      rw [map_sum,map_sum]
      exact Finset.sum_congr rfl fun t _ => term t
    _ = _ := rfl

theorem Compatible.twist {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    {h : U'.val ≤ U.val} {c : AffineFrame ρ f B F r} {d : AffineFrame ρ f B' F r}
    (e : Compatible h c d) (W : ICycle ι)
    (x : fieldSections ρ f (twisted E F W) U.val) :
    d.rep W (restrict ρ f (twisted E F W) h x) = c.rep W x := by
  let m := cycleTwistι (integralCycleIdeal E W) F
  exact (congrArg d.generic (app_res m h x)).trans (e.all_sections (m.app U.val x))

structure CompatibleFrames (h : U'.val ≤ U.val)
    (c : FramedOpen ρ f E O S L atlas U) (d : FramedOpen ρ f E O S L atlas U') : Prop where
  line : Compatible h c.line d.line
  fields : Compatible h c.fields d.fields
  functions : Compatible h c.functions d.functions

theorem meets_of_le {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    (h : U'.val ≤ U.val) (i : ι) (hi : B'.places.meets i) : B.places.meets i := by
  obtain ⟨x,hx,he⟩ := (B'.visible i).mp hi
  exact (B.visible i).mpr ⟨x,h hx,he⟩

structure RationalPair (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (O S L : X.Modules) (atlas : Atlas P a) where
  opens : Cover X
  affineOver : IsAffineOpen opens.over
  left : FramedOpen ρ f E O S L atlas ⟨opens.U,opens.affineU⟩
  right : FramedOpen ρ f E O S L atlas ⟨opens.V,opens.affineV⟩
  overlap : FramedOpen ρ f E O S L atlas ⟨opens.over,affineOver⟩
  left_res : CompatibleFrames opens.l left overlap
  right_res : CompatibleFrames opens.r right overlap

namespace RationalPair

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    (C : RationalPair ρ f E O S L atlas) (hW : 0 ≤ W)

def source : AffineFlags atlas W Bool :=
  Representation.flags
    (Representation.pair (Representation.single C.left.line hW) (Representation.single C.right.line hW))
    (Representation.pair (Representation.single C.left.fields hW) (Representation.single C.right.fields hW))
    (Representation.pair (Representation.single C.left.functions hW) (Representation.single C.right.functions hW))

def target : AffineFlags atlas W Unit :=
  Representation.flags
    (Representation.single C.overlap.line hW) (Representation.single C.overlap.fields hW)
    (Representation.single C.overlap.functions hW)

private def fromLeft (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (F : X.Modules) (B : Cover X) :=
  (restrict ρ f F B.l).comp (LinearMap.fst K
    (fieldSections ρ f F B.U) (fieldSections ρ f F B.V))

private def fromRight (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (F : X.Modules) (B : Cover X) :=
  (restrict ρ f F B.r).comp (LinearMap.snd K
    (fieldSections ρ f F B.U) (fieldSections ρ f F B.V))

def leftFace : Face (C.source hW) (C.target hW) true where
  meets := meets_of_le (B := C.left.ringData) (B' := C.overlap.ringData) C.opens.l
  l := fromLeft ρ f (twisted E L W) C.opens
  s := fromLeft ρ f (twisted E S W) C.opens
  o := fromLeft ρ f (twisted E O W) C.opens
  scalar x := C.left_res.line.twist W x.1
  one x := C.left_res.fields.twist W x.1
  two x := C.left_res.functions.twist W x.1

def rightFace : Face (C.source hW) (C.target hW) false where
  meets := meets_of_le (B := C.right.ringData) (B' := C.overlap.ringData) C.opens.r
  l := fromRight ρ f (twisted E L W) C.opens
  s := fromRight ρ f (twisted E S W) C.opens
  o := fromRight ρ f (twisted E O W) C.opens
  scalar x := C.right_res.line.twist W x.2
  one x := C.right_res.fields.twist W x.2
  two x := C.right_res.functions.twist W x.2

def face : ∀ b : Bool, Face (C.source hW) (C.target hW) b
  | true => C.leftFace hW
  | false => C.rightFace hW

end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.functions
#print axioms QHD.StacksBridge.OpenCech.Compatible.twist
#print axioms QHD.StacksBridge.OpenCech.RationalPair.face
