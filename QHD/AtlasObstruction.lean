import QHD.IntrinsicObstruction
import QHD.StacksBridge.CoreEvaluation

/-!
# The obstruction from a divisorial description of the log surface

The power trivialization, rational representatives, affine gluing and
detection of sections are geometric inputs. The logarithmic connection,
the restriction square, the unit, and the computation on the non-end
core are derived from them. The zero block and terminal thickenings
still use their earlier chart hypotheses.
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

structure AtlasGeometry (ρ : K →+* A) (f : X ⟶ Spec (.of A))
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
  zero : ZeroCharts ρ f E M O S L normal
  terminal : TerminalCharts ρ f E M O S L

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

def AtlasGeometry.realize (G : AtlasGeometry ρ f E M O S L H)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    LogGeometry ρ f E M O S L where
  connected := G.connected
  acyclic := G.acyclic
  nodes := G.nodes
  rational := G.rational
  unit := G.model.units
  component := G.component
  structureTwists := G.structureTwists
  logTwists := G.logTwists
  normal := G.normal
  core := G.evaluation.coordinates G.structureTwists.restrictions G.logTwists.restrictions
    (M.cutConnected_of_connected G.connected) G.nodes R.simple (abc_diagonal_bounds b R).1
  squares := G.model.squares G.logTwists.restrictions
  zero := G.zero
  terminal := G.terminal

variable [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
  [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem atlas_logarithmic_bound (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : AtlasGeometry ρ f E M O S L H) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  logarithmic_bound r b R (G.realize b R)

variable {B : Type u} [CommRing B] [Algebra K B] [Algebra K A]
    {π : B →ₐ[K] A} {t : B} {F : Type w} [Field F]
    {Y Z : SurfaceData K} {W : SurfaceData F} {e : ℤ}

theorem no_qhd_atlas (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : AtlasGeometry (algebraMap K A) f E M O S L H)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) (disk : e = 1) : False :=
  no_qhd_intrinsic b R r (G.realize b R) D P frame charts cmp disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.AtlasGeometry.realize
#print axioms QHD.StacksBridge.atlas_logarithmic_bound
#print axioms QHD.StacksBridge.no_qhd_atlas
