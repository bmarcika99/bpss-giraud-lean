import QHD.RationalObstruction
import QHD.StacksBridge.UntwistedSymbols

/-! # Two-node obstruction with component comparisons at order zero

The affine pair is independent of the least feasible cycle. For the
terminal step, all component comparisons concern the untwisted normal
sequence on the two original opens. The overlap and positive twists are
handled by the determinant construction. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T N : X.Modules}

structure SymbolGeometry (ρ : K →+* A) (f : X ⟶ Spec (.of A))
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
  cover : OpenCech.RationalPair ρ f E O S L model.atlas
  agreement : cover.BranchData component normal

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

def SymbolGeometry.toRational (G : SymbolGeometry ρ f E M O S L H) :
    RationalGeometry ρ f E M O S L H where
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
    intro W _ _ hW
    exact ⟨G.cover,G.agreement.layers G.logTwists hW⟩

variable [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

theorem symbol_logarithmic_bound (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : SymbolGeometry ρ f E M O S L H) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  rational_logarithmic_bound b R r G.toRational

variable {B : Type u} [CommRing B] [Algebra K B] [Algebra K A]
    {π : B →ₐ[K] A} {t : B} {F : Type w} [Field F]
    {Y Z : SurfaceData K} {W : SurfaceData F} {e : ℤ}

theorem no_qhd_symbols (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : SymbolGeometry (algebraMap K A) f E M O S L H)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) (disk : e = 1) : False :=
  no_qhd_rational b R r G.toRational D P frame charts cmp disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.SymbolGeometry.toRational
#print axioms QHD.StacksBridge.symbol_logarithmic_bound
#print axioms QHD.StacksBridge.no_qhd_symbols
