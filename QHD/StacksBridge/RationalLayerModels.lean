import QHD.StacksBridge.RationalPair
import QHD.StacksBridge.AffineCechComparison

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
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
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

#print axioms QHD.StacksBridge.OpenCech.RationalPair.lineModel
#print axioms QHD.StacksBridge.OpenCech.RationalPair.fieldModel
#print axioms QHD.StacksBridge.OpenCech.RationalPair.functionModel
