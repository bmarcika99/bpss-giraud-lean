import QHD.StacksBridge.AmbientCech
import QHD.StacksBridge.DivisorialModel
import QHD.Log.TwoOpenFlags

/-! # The terminal logarithmic comparison on finite cycles -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w
namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
    [Algebra ℚ K] {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι}
    {t : ComponentSequences E O S L} {H : Type w} [Field H] [Algebra K H]

/-- These inputs concern affine sections, restrictions to components
and Čech maps on the ambient resolution. The rational plane and all
the exceptional frames are those of the given divisorial model. -/
structure TerminalCover (G : DivisorialModel ρ f M t H) (W : ICycle ι) where
  cover : QHD.Log.DoubleCover G.atlas W
  line : AmbientCech ρ f E L W cover.dl
  fields : AmbientCech ρ f E S W cover.ds
  functions : AmbientCech ρ f E O W cover.do'

def HasTerminalCover (G : DivisorialModel ρ f M t H) : Prop :=
  ∀ W, M.LeastFeasible (logClass G.z) W →
    (∀ i, 0 < residue (logClass G.z) W i) → Nonempty (TerminalCover G W)

variable {G : DivisorialModel ρ f M t H} {W D : ICycle ι}
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f] [O.IsCoherent] [S.IsCoherent]
    [L.IsCoherent]

/-- Works for arbitrary effective cycles, including nonuniform and
nonreduced ones. -/
theorem TerminalCover.normal (C : TerminalCover G W) (r : ExceptionalFamily f E)
    (hp : ∀ i, 0 < residue (logClass G.z) W i) (h : 0 ≤ D) :
    HasNormalCharts (residue (logClass G.z) W)
      (fieldH ρ f 1 (onCycle E L W D)) (fieldH ρ f 1 (onCycle E S W D))
      (fieldH ρ f 1 (onCycle E O W D)) := by
  obtain ⟨d⟩ := C.cover.U.connection_exists
  obtain ⟨e⟩ := C.cover.V.connection_exists
  obtain ⟨l,el,sl⟩ := C.line.on_cycle r h
  obtain ⟨s,es,ss⟩ := C.fields.on_cycle r h
  obtain ⟨o,eo,so⟩ := C.functions.on_cycle r h
  exact ⟨⟨d.row.row h,e.row.row h,C.cover.dl.reduce h,C.cover.ds.reduce h,
    C.cover.do'.reduce h,C.cover.square₀ d e h,C.cover.square₁ d e h,l,s,o,
    el,es,eo,sl,ss,so⟩,d.filtered hp C.cover.charts h,e.filtered hp C.cover.overlap h⟩

theorem HasTerminalCover.charts (a : HasTerminalCover G) (r : ExceptionalFamily f E) :
    TerminalCharts ρ f E M O S L := by
  intro z W hz hw hp n _
  have he : z = G.z := M.anticanonical_unique hz G.adjunction
  subst z
  obtain ⟨C⟩ := a W hw hp
  exact C.normal r hp (uniform_nonneg n)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.TerminalCover.normal
#print axioms QHD.StacksBridge.HasTerminalCover.charts
