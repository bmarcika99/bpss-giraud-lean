import QHD.StacksBridge.CechQuotient
import QHD.StacksBridge.TerminalCover

/-! # Terminal charts from ordinary section identifications -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
    [Algebra ℚ K] {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι}
    {t : ComponentSequences E O S L} {H : Type w} [Field H] [Algebra K H]

/-- All three descriptions use the same two opens and the same rational
frame. The identifications here are in degree zero only. -/
structure CechLogCover (G : DivisorialModel ρ f M t H) (W : ICycle ι) where
  opens : OpenCech.Cover X
  charts : QHD.Log.DoubleCover G.atlas W
  line : OpenCech.SectionModel ρ f E L W opens charts.dl
  fields : OpenCech.SectionModel ρ f E S W opens charts.ds
  functions : OpenCech.SectionModel ρ f E O W opens charts.do'

def HasCechLogCover (G : DivisorialModel ρ f M t H) : Prop :=
  ∀ W, M.LeastFeasible (logClass G.z) W →
    (∀ i, 0 < residue (logClass G.z) W i) → Nonempty (CechLogCover G W)

variable {G : DivisorialModel ρ f M t H} {W : ICycle ι}
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

def CechLogCover.terminal (C : CechLogCover G W) : TerminalCover G W :=
  ⟨C.charts,C.line.ambient,C.fields.ambient,C.functions.ambient⟩

theorem HasCechLogCover.terminal (a : HasCechLogCover G) : HasTerminalCover G := by
  intro W h hp
  obtain ⟨C⟩ := a W h hp
  exact ⟨C.terminal⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.CechLogCover.terminal
#print axioms QHD.StacksBridge.HasCechLogCover.terminal
