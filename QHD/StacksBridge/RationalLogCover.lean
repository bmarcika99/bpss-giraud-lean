import QHD.StacksBridge.RationalPair
import QHD.StacksBridge.CechLogCover

/-! # The terminal cover from affine frames and component symbols

The remaining layer data concern reduction on one exceptional component.
The two spaces in the Čech map, its sign, and the image of each deeper
twist are fixed by the sheaf construction. -/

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
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

namespace RationalPair
variable (C : RationalPair ρ f E O S L atlas) (hW : 0 ≤ W)

structure LayerCharts : Prop where
  pair : ∀ D i, 0 ≤ D → Nonempty ((C.source hW).Coordinates D i)
  overlapCoordinates : ∀ D i, 0 ≤ D → Nonempty ((C.target hW).Coordinates D i)

def double (s : C.LayerCharts hW) : DoubleCover atlas W :=
  ⟨C.source hW,C.target hW,C.face hW,s.pair,s.overlapCoordinates⟩

def lineModel (s : C.LayerCharts hW) :
    SectionModel ρ f E L W C.opens (C.double hW s).dl where
  pair := LinearEquiv.refl K _
  overlap := LinearEquiv.refl K _
  difference _ := rfl
  image _ _ _ := Iff.rfl

def fieldModel (s : C.LayerCharts hW) :
    SectionModel ρ f E S W C.opens (C.double hW s).ds where
  pair := LinearEquiv.refl K _
  overlap := LinearEquiv.refl K _
  difference _ := rfl
  image _ _ _ := Iff.rfl

def functionModel (s : C.LayerCharts hW) :
    SectionModel ρ f E O W C.opens (C.double hW s).do' where
  pair := LinearEquiv.refl K _
  overlap := LinearEquiv.refl K _
  difference _ := rfl
  image _ _ _ := Iff.rfl

end RationalPair
end QHD.StacksBridge.OpenCech

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry OpenCech

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
    [Algebra ℚ K] {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι}
    {t : ComponentSequences E O S L} {H : Type w} [Field H] [Algebra K H]
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

def HasRationalCover (G : DivisorialModel ρ f M t H) : Prop :=
  ∀ W, M.LeastFeasible (logClass G.z) W →
    (∀ i, 0 < residue (logClass G.z) W i) → ∀ hW : 0 ≤ W,
      ∃ C : RationalPair ρ f E O S L G.atlas, C.LayerCharts hW

theorem HasRationalCover.cech {G : DivisorialModel ρ f M t H}
    (a : HasRationalCover G) (hz : ∀ i, 0 < G.z i) : HasCechLogCover G := by
  intro W hw hp
  have hW := M.log_feasible_nonneg hz hw.1
  obtain ⟨C,s⟩ := a W hw hp hW
  exact ⟨⟨C.opens,C.double hW s,C.lineModel hW s,C.fieldModel hW s,C.functionModel hW s⟩⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.OpenCech.RationalPair.lineModel
#print axioms QHD.StacksBridge.OpenCech.RationalPair.fieldModel
#print axioms QHD.StacksBridge.OpenCech.RationalPair.functionModel
#print axioms QHD.StacksBridge.HasRationalCover.cech
