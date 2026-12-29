import QHD.CechObstruction
import QHD.StacksBridge.RationalLogCover

/-! # The two-node obstruction with rational frames on actual sections

The terminal affine hypothesis is about matrix splittings of the untwisted modules,
normal coordinate rings, Cartier data, local frames and component
symbols. The Čech section identifications for all three sheaves and their
effective twists are consequences. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T N : X.Modules}

structure RationalGeometry (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (M : Intersection ι) (O S L : X.Modules)
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    (H : Type w') [Field H] [Algebra K H] where
  connected : M.supportGraph.Connected
  acyclic : M.supportGraph.IsAcyclic
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 O)
  component : ι → EmbeddedLine ρ f
  structureTwists : ComponentTwists component E M O 0
  logTwists : ComponentTwists component E M L (logDegree M)
  normal : ComponentSequences E O S L
  evaluation : CoreEvaluation ρ f M normal
  model : DivisorialModel ρ f M normal H
  branches : MarkedBranches ρ f M model.z normal
  terminal : HasRationalCover model

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

def RationalGeometry.cech (G : RationalGeometry ρ f E M O S L H)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    CechLogGeometry ρ f E M O S L H where
  connected := G.connected
  acyclic := G.acyclic
  nodes := G.nodes
  rational := G.rational
  component := G.component
  structureTwists := G.structureTwists
  logTwists := G.logTwists
  normal := G.normal
  evaluation := G.evaluation
  model := G.model
  branches := G.branches
  terminal := by
    obtain ⟨hd,hs⟩ := abc_diagonal_bounds b R
    exact G.terminal.cech (M.anticanonical_pos G.model.adjunction
      (M.cutConnected_of_connected G.connected) hd hs)

variable [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

theorem rational_logarithmic_bound (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : RationalGeometry ρ f E M O S L H) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  cech_logarithmic_bound b R r (G.cech b R)

variable {B : Type u} [CommRing B] [Algebra K B] [Algebra K A]
    {π : B →ₐ[K] A} {t : B} {F : Type w} [Field F]
    {Y Z : SurfaceData K} {W : SurfaceData F} {e : ℤ}

theorem no_qhd_rational (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : RationalGeometry (algebraMap K A) f E M O S L H)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) (disk : e = 1) : False :=
  no_qhd_cech b R r (G.cech b R) D P frame charts cmp disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.RationalGeometry.cech
#print axioms QHD.StacksBridge.rational_logarithmic_bound
#print axioms QHD.StacksBridge.no_qhd_rational
