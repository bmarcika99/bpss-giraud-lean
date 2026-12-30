import QHD.StacksBridge.GoodCharacteristicBound
import QHD.StacksBridge.TangentCohomology
import QHD.StacksBridge.DivisorialCover
import QHD.StacksBridge.ResolutionNormality
import QHD.StacksBridge.LogTangentPresentation
import QHD.StacksBridge.LineFrameData
import QHD.StacksBridge.NormalAdjunctionData

/-! # Construct parameter geometry without characteristic zero

The scalar cover supplies the differential and ambient frames. The existing
line, axis, crossing and adjunction constructors then produce the component
twists, normal sequences, core coordinates and forest marks.

The power is retained in the record throughout this construction. In
particular, its exponent is the exponent used by the finite arithmetic
certificate. The last theorem transports the bound to the intrinsic
logarithmic tangent sheaf.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v w

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Lattice OpenCech LogTangent
open QHD.Geometry.CoreMatching

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 560000

attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [NeZero (2 : K)]
    [Algebra K A] [IsNoetherianRing A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)} [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f} {V : Cover X}
    {D : TangentCharts C E M V}
    {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

namespace LineFrameGeometry

variable (G : LineFrameGeometry D H)

/-- Construct all fields of `ParameterGeometry` from the scalar cover.
Only the selected frames are chosen; the power and atlas remain the
original fields of `G`. -/
def parameters (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
    letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
      Tangent.coherent (resolutionOver (algebraMap K A) f)
    letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
      _root_.isQuasicoherent_of_isCoherent _
    letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
    letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
    letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
    letI : (D.ambient.equations G.snc).presentation.logSheaf.IsCoherent :=
      (D.ambient.equations G.snc).log_coherent
    letI : (D.divisors.logLine
      (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))).IsCoherent :=
        D.divisors.logLine_coherent (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))
    ParameterGeometry (algebraMap K A) f E M C (structureModule X)
      (D.ambient.equations G.snc).presentation.logSheaf
      (D.divisors.logLine (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))) H := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
    Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  let N := D.ambient.equations G.snc
  letI : N.presentation.logSheaf.IsCoherent := N.log_coherent
  let invK := Tangent.canonical_inv (resolutionOver (algebraMap K A) f)
  letI : (D.divisors.logLine invK).IsCoherent := D.divisors.logLine_coherent invK
  let scalar : ScalarFrames D (D.divisors.logLine invK) G.charts :=
    Classical.choice (G.cover.realize invK)
  let frames := Classical.choose (scalar.realize G.snc)
  let normal : NormalAdjunction D.ambient G.snc H := {
    nodes := G.nodes
    rational := G.rational
    invK := invK
    power := G.power
    charts := G.charts
    frames := frames
    ordinary := Classical.choose_spec (scalar.realize G.snc) }
  exact ((normal.lines.axis.crossing b R).adjunction b R).components.parameters

/-- The constructor does not change the power or its exponent. -/
theorem parameters_power (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
    letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
      Tangent.coherent (resolutionOver (algebraMap K A) f)
    letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
      _root_.isQuasicoherent_of_isCoherent _
    letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
    letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
    letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
    letI : (D.ambient.equations G.snc).presentation.logSheaf.IsCoherent :=
      (D.ambient.equations G.snc).log_coherent
    letI : (D.divisors.logLine
      (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))).IsCoherent :=
        D.divisors.logLine_coherent (Tangent.canonical_inv (resolutionOver (algebraMap K A) f))
    (G.parameters b R).power = G.power := rfl

/-- The bound, finiteness and normal bundle correction apply to the
intrinsic logarithmic and ordinary tangent sheaves. -/
theorem goodCharacteristic_intrinsic_cohomology [IsLocalRing A]
    (r : ExceptionalFamily f E)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    {W T : ICycle ι} (hw : M.LeastFeasible (Intersection.logClass M.canonicalCycle) W)
    (hT : 0 ≤ T) (hcor : ∀ i, M.irow T i ≤ -max 0 (M.irow W i))
    {x i y : ι} {p q : ℤ} (chain : CoreChain M x i y p q)
    (hx : 3 ≤ M.valency x) (hy : 3 ≤ M.valency y)
    (hbad : (M.geometricBadInteger G.power.extra W T q : K) ≠ 0) :
    let S := logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) E
    let T₀ := tangentSheaf (resolutionOver (algebraMap K A) f)
    FiniteDimensional K (fieldH (algebraMap K A) f 1 S) ∧
    FiniteDimensional K (fieldH (algebraMap K A) f 1 T₀) ∧
      (hDim (algebraMap K A) f 1 S : ℤ) + M.matrixFramingSum ≤ 0 ∧
      (hDim (algebraMap K A) f 1 T₀ : ℤ) =
        hDim (algebraMap K A) f 1 S + ∑ i, (-M.entry i i - 1) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
    Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  let N := D.ambient.equations G.snc
  letI : N.presentation.logSheaf.IsCoherent := N.log_coherent
  let invK := Tangent.canonical_inv (resolutionOver (algebraMap K A) f)
  letI : (D.divisors.logLine invK).IsCoherent := D.divisors.logLine_coherent invK
  let P := G.parameters b R
  have hp : P.power = G.power := G.parameters_power b R
  have he : (M.geometricBadInteger P.power.extra W T q : K) =
      (M.geometricBadInteger G.power.extra W T q : K) :=
    congrArg (fun d : QHD.Log.PowerData K H M =>
      (M.geometricBadInteger d.extra W T q : K)) hp
  have hbad' : (M.geometricBadInteger P.power.extra W T q : K) ≠ 0 :=
    fun hz => hbad (he.symm.trans hz)
  have bound := P.goodCharacteristic_bound r b R hw hT hcor chain hx hy hbad'
  letI : FiniteDimensional K (fieldH (algebraMap K A) f 1 N.presentation.logSheaf) :=
    P.logarithmic_h1_finite r
  have correction := TangentRestriction.cohomology_of_finite r N.presentation.restriction
    (abc_diagonal_bounds b R).1
  obtain ⟨e,_⟩ := D.exists_logarithmicTangentIso G.snc
  rw [← hDim_iso (algebraMap K A) f 1 e] at bound correction
  exact ⟨Module.Finite.equiv (fieldEquiv (algebraMap K A) f 1 e.symm),
    correction.1, bound, correction.2⟩

/-- The finite-characteristic comparison applies to the actual
logarithmic tangent sheaf, after identifying the two normal kernels. -/
theorem goodCharacteristic_intrinsic_bound [IsLocalRing A]
    (r : ExceptionalFamily f E)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    {W T : ICycle ι} (hw : M.LeastFeasible (Intersection.logClass M.canonicalCycle) W)
    (hT : 0 ≤ T) (hcor : ∀ i, M.irow T i ≤ -max 0 (M.irow W i))
    {x i y : ι} {p q : ℤ} (chain : CoreChain M x i y p q)
    (hx : 3 ≤ M.valency x) (hy : 3 ≤ M.valency y)
    (hbad : (M.geometricBadInteger G.power.extra W T q : K) ≠ 0) :
    (hDim (algebraMap K A) f 1
      (logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) E) : ℤ) +
      M.matrixFramingSum ≤ 0 :=
  (G.goodCharacteristic_intrinsic_cohomology r b R hw hT hcor chain hx hy hbad).2.2.1

end LineFrameGeometry
end QHD.StacksBridge
