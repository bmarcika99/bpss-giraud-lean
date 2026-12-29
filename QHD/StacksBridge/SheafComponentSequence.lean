import QHD.StacksBridge.AffineExactness
import QHD.StacksBridge.BranchLinearity

/-! # The sheaf normal sequence for every effective twist

Construct the two morphisms in X.Modules by affine descent and prove
short exactness by localization. All component restrictions are the
original cokernels on X. There is no input sequence or splitting. -/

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


theorem component_qc (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W : ICycle ι) (i : ι) : (onComponent E F W i).IsQuasicoherent := by
  letI := twisted_qc E F W
  unfold onComponent onCycle
  infer_instance

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

namespace FramedOpen

theorem exact_of_apps {B : FramedOpen ρ f E O S L atlas U}
    (j : B.Inclusion W i) (q : B.Tangent W i)
    (hW : 0 ≤ W) (p : B.ringData.places.HasPair i)
    {α : onComponent E O W i ⟶ onComponent E S W i}
    {β : onComponent E S W i ⟶ onComponent E L W i}
    (ha : ∀ x, α.app U.val x = j.overRing x)
    (hb : ∀ y, β.app U.val y = q.overRing y) :
    ExactSections α β U.val := by
  unfold ExactSections
  rw [show ⇑(α.app U.val) = ⇑j.overRing from funext ha,
      show ⇑(β.app U.val) = ⇑q.overRing from funext hb]
  exact ⟨j.injective hW,q.kernel j hW p,q.surjective hW p⟩

end FramedOpen

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

structure SheafLayer (W : ICycle ι) (i : ι) where
  seq : NormalSequence (onComponent E O W i) (onComponent E S W i) (onComponent E L W i)
  leftN : C.left.Inclusion W i
  rightN : C.right.Inclusion W i
  leftT : C.left.Tangent W i
  rightT : C.right.Tangent W i
  nU : ∀ x, seq.normal.app C.opens.U x = leftN.overRing x
  nV : ∀ x, seq.normal.app C.opens.V x = rightN.overRing x
  tU : ∀ x, seq.tangent.app C.opens.U x = leftT.overRing x
  tV : ∀ x, seq.tangent.app C.opens.V x = rightT.overRing x

variable {C}

theorem Pairs.sheafLayer_exists (p : C.Pairs) (hW : 0 ≤ W) (i : ι) :
    Nonempty (C.SheafLayer W i) := by
  letI := component_qc E O W i
  letI := component_qc E S W i
  letI := component_qc E L W i
  obtain ⟨l⟩ := C.left.inclusion_exists hW (p.left i)
  obtain ⟨r⟩ := C.right.inclusion_exists hW (p.right i)
  obtain ⟨o⟩ := C.overlap.inclusion_exists hW (p.overlap i)
  obtain ⟨α,hu,hv⟩ := C.opens.descend_arrow (F := onComponent E O W i)
    (G := onComponent E S W i) C.affineOver l.overRing r.overRing o.overRing
    (fun x => l.natural C.left_res o x) (fun x => r.natural C.right_res o x)
  obtain ⟨a⟩ := C.left.tangent_exists hW (p.left i)
  obtain ⟨b⟩ := C.right.tangent_exists hW (p.right i)
  obtain ⟨c⟩ := C.overlap.tangent_exists hW (p.overlap i)
  obtain ⟨β,gu,gv⟩ := C.opens.descend_arrow (F := onComponent E S W i)
    (G := onComponent E L W i) C.affineOver a.overRing b.overRing c.overRing
    (fun x => a.natural C.left_res c x) (fun x => b.natural C.right_res c x)
  have eu := FramedOpen.exact_of_apps (α := α) (β := β) l a hW (p.left i) hu gu
  have ev' := FramedOpen.exact_of_apps (α := α) (β := β) r b hW (p.right i) hv gv
  have hz := C.opens.composite_zero eu ev'
  exact ⟨⟨⟨α,β,hz,C.opens.short_exact eu ev' hz⟩,l,r,a,b,hu,hv,gu,gv⟩⟩

def Pairs.sheafLayer (p : C.Pairs) (hW : 0 ≤ W) (i : ι) : C.SheafLayer W i :=
  Classical.choice (p.sheafLayer_exists hW i)

/-- The sequence required in the resolution argument, constructed from
the same two rational frames for every effective twist. -/
def Pairs.sequences (p : C.Pairs) : ComponentSequences E O S L :=
  fun _ i h => (p.sheafLayer h i).seq

namespace SheafLayer

variable (d : C.SheafLayer W i)

def normalH0 : C.NormalH0 W i where
  map := fieldMap ρ f 0 d.seq.normal
  left := d.leftN
  right := d.rightN
  onLeft y := (atOpen_map ρ f C.opens.U d.seq.normal y).trans (d.nU _)
  onRight y := (atOpen_map ρ f C.opens.V d.seq.normal y).trans (d.nV _)

def tangentH0 : C.TangentH0 W i where
  map := fieldMap ρ f 0 d.seq.tangent
  left := d.leftT
  right := d.rightT
  onLeft y := (atOpen_map ρ f C.opens.U d.seq.tangent y).trans (d.tU _)
  onRight y := (atOpen_map ρ f C.opens.V d.seq.tangent y).trans (d.tV _)

theorem normal_eq (j : C.NormalH0 W i) :
    fieldMap ρ f 0 d.seq.normal = j.map := d.normalH0.unique j

theorem tangent_eq (q : C.TangentH0 W i) :
    fieldMap ρ f 0 d.seq.tangent = q.map := d.tangentH0.unique q

theorem arrows_unique (d' : C.SheafLayer W i) :
    d.seq.normal = d'.seq.normal ∧ d.seq.tangent = d'.seq.tangent := by
  letI := component_qc E O W i
  letI := component_qc E S W i
  letI := component_qc E L W i
  constructor
  · apply C.opens.hom_ext
    · intro x
      rw [d.nU,d'.nU]
      exact LinearMap.congr_fun (d.leftN.unique d'.leftN) x
    · intro x
      rw [d.nV,d'.nV]
      exact LinearMap.congr_fun (d.rightN.unique d'.rightN) x
  · apply C.opens.hom_ext
    · intro x
      rw [d.tU,d'.tU]
      exact LinearMap.congr_fun (d.leftT.unique d'.leftT) x
    · intro x
      rw [d.tV,d'.tV]
      exact LinearMap.congr_fun (d.rightT.unique d'.rightT) x

end SheafLayer
end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.sheafLayer_exists
#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.sequences
#print axioms QHD.StacksBridge.OpenCech.RationalPair.SheafLayer.normal_eq
#print axioms QHD.StacksBridge.OpenCech.RationalPair.SheafLayer.tangent_eq
#print axioms QHD.StacksBridge.OpenCech.RationalPair.SheafLayer.arrows_unique
