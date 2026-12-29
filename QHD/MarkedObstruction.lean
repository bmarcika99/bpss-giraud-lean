import QHD.AtlasObstruction
import QHD.StacksBridge.ConormalSections

/-!
# The obstruction with the marked zero divisor

The remaining geometric data include the normalization sheaves,
their node evaluations, the two affine charts for each marked component
and the positive-residue comparison on terminal thickenings. The
polynomial constraints on the zero block are derived from the charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T N : X.Modules}

structure MarkedGeometry (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (M : Intersection ι) (O S L : X.Modules)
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
  terminal : TerminalCharts ρ f E M O S L

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

def MarkedGeometry.toAtlas (G : MarkedGeometry ρ f E M O S L H)
    (R : MatrixRealization g k.finalWeight M) :
    AtlasGeometry ρ f E M O S L H where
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
  zero := MarkedBranches.zero_charts G.model.adjunction R.simple
    (M.cutConnected_of_connected G.connected) G.nodes G.branches
  terminal := G.terminal

theorem MarkedGeometry.zero_injection (G : MarkedGeometry ρ f E M O S L H)
    (R : MatrixRealization g k.finalWeight M) :
    ∃! J : zeroSections ρ f E M G.model.z S →ₗ[K] zeroSections ρ f E M G.model.z O,
      Function.Injective J ∧ ∀ x i, G.branches.branchNormal i (J x) =
        G.branches.fields.restrict i x :=
  G.branches.conormal_injection G.model.adjunction R.simple
    (M.cutConnected_of_connected G.connected) G.nodes (M.leafPeelable_of_support_acyclic G.acyclic)

variable [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
  [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem marked_logarithmic_bound (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : MarkedGeometry ρ f E M O S L H) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  atlas_logarithmic_bound b R r (G.toAtlas R)

variable {B : Type u} [CommRing B] [Algebra K B] [Algebra K A]
    {π : B →ₐ[K] A} {t : B} {F : Type w} [Field F]
    {Y Z : SurfaceData K} {W : SurfaceData F} {e : ℤ}

theorem no_qhd_marked (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : MarkedGeometry (algebraMap K A) f E M O S L H)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) (disk : e = 1) : False :=
  no_qhd_atlas b R r (G.toAtlas R) D P frame charts cmp disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.MarkedGeometry.toAtlas
#print axioms QHD.StacksBridge.MarkedGeometry.zero_injection
#print axioms QHD.StacksBridge.marked_logarithmic_bound
#print axioms QHD.StacksBridge.no_qhd_marked
