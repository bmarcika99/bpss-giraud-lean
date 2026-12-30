import QHD.LineFamily
import QHD.StacksBridge.AmbientFrames

/-! # The family obstruction using ordinary derivations and equations

Use the conormal class to form the derivative, then apply the family
comparison with the log canonical line and the resulting kernel.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {T : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} {Y : ι → EmbeddedLine ρ f}
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    [Algebra K Γ(X,V.over)]
    [T.IsQuasicoherent] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]

structure NormalAdjunction (D : OpenCech.AmbientData Y E M T V) (h : D.SNC)
    [(D.equations h).presentation.logSheaf.IsCoherent]
    (H : Type w) [Field H] [Algebra K H] where
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 (structureModule X))
  invK : InvertibleLine (canonicalTwo (resolutionOver ρ f))
  power : QHD.Log.PowerData K H M
  charts : QHD.Log.ParameterAtlas power
  frames : OpenCech.AmbientFrames D h (D.divisors.logLine invK) charts
  ordinary : frames.frames.cover.Exhausts

namespace NormalAdjunction

variable {D : OpenCech.AmbientData Y E M T V} {h : D.SNC}
    [(D.equations h).presentation.logSheaf.IsCoherent]
    (G : NormalAdjunction D h H)

def lines : StandardAdjunction (D.equations h) E H where
  nodes := G.nodes
  rational := G.rational
  divisors := D.divisors
  invK := G.invK
  power := G.power
  charts := G.charts
  frames := G.frames.frames
  ordinary := G.ordinary
  opens := D.opens

include G in
theorem bound [Algebra ℚ K] [CharZero K]
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (b : Built k g m) (a : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 (D.equations h).presentation.logSheaf : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.lines.bound r b a

end NormalAdjunction

end QHD.StacksBridge

#print axioms QHD.StacksBridge.NormalAdjunction.lines
#print axioms QHD.StacksBridge.NormalAdjunction.bound

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice
open QHD.Deformation.RationalHomology
open Stacks.AlgebraicGeometry.CoherenceCriteria

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {T : X.Modules}
    {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    [Algebra K Γ(X,V.over)]
    [Algebra K A] [IsNoetherianRing A] [IsProper f] [T.IsCoherent]
    {C : ι → EmbeddedLine (algebraMap K A) f}

/-- All three coherence instances come from the family assumptions and
the local transversality proof. -/
def NormalInput (D : OpenCech.AmbientData C E M T V)
    (H : Type w) [Field H] [Algebra K H] : Prop :=
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  ∃ h : D.SNC,
    letI : (D.equations h).presentation.logSheaf.IsCoherent := (D.equations h).log_coherent
    Nonempty (NormalAdjunction D h H)

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem normals_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.AmbientData C E M T V)
    (G : NormalInput D H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X) T Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨h,hh⟩ := G
  letI : (D.equations h).presentation.logSheaf.IsCoherent := (D.equations h).log_coherent
  obtain ⟨G'⟩ : Nonempty (NormalAdjunction D h H) := hh
  exact lines_betti_two b a r (D.equations h) G'.lines P U hf ht

theorem no_qhd_normals_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.AmbientData C E M T V)
    (G : NormalInput D H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X) T Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI := disk.1
  have e := normals_betti_two b a r D G P U disk.finite (disk.2 4 (by decide))
  rw [betti_vanish (disk.2 1 (by decide)),betti_vanish (disk.2 3 (by decide)),
    betti_vanish (disk.2 2 (by decide))] at e
  omega

end QHD.StacksBridge

#print axioms QHD.StacksBridge.normals_betti_two
#print axioms QHD.StacksBridge.no_qhd_normals_family
