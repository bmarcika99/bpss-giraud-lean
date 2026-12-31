import QHD.StacksBridge.GiraudTangentPushforward
import QHD.StacksBridge.GiraudWahlComparison

/-! # The BPSS formula on a projective compactification

Both Leray edges are constructed. The remaining global inputs are the
topological replacement and the two surface Riemann--Roch identities.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.FormalFunctions

universe u v

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech LogTangent
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 740000

attribute [local instance_reducible] SurfaceData.ofProper SurfaceData.ofProperTangent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {K J : Type u} [Field K] [CharZero K] [Field J]
    {Y Z W : Scheme.{u}} {y : Y ⟶ Spec (.of K)} {w : W ⟶ Spec (.of J)}
    [IsProper y] [LocallyOfFinitePresentation y] [IsProper w] [LocallyOfFinitePresentation w]
    {D : SurfaceFamily (SurfaceData.ofProperTangent y) (SurfaceData.ofProperTangent w)}
    {x : Y} [Algebra K (Y.presheaf.stalk x)]
    [Algebra K Γ(D.base,⊤)] [Algebra (Polynomial K) Γ(D.base,⊤)]
    [IsScalarTower K (Polynomial K) Γ(D.base,⊤)]
    [IsAffine D.base] [IsDedekindDomain Γ(D.base,⊤)] [IsLocallyNoetherian D.base]
    [Algebra K (D.ambientLocal x)]
    [Algebra (Polynomial K) (D.ambientLocal x)] [IsScalarTower K (Polynomial K) (D.ambientLocal x)]
    {ρ : Z ⟶ Y} [IsIntegral Y] [IsNormal Y] [IsIntegral Z]
    [LocallyOfFinitePresentation (ρ ≫ y)]
    {C : ι → EmbeddedLine (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x)}
    {F : TopCat.{0}}

/-- Wahl's equality and the strict Euler obstruction on the actual local
base change. The logarithmic term is the intrinsic normal kernel. -/
theorem SurfaceFamily.StalkParameter.giraud_wahl_of_projective
    (projective : IsProjectiveMorphism ρ)
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (hx : IsClosed ({x} : Set Y)) (bir : IsBirational ρ)
    (away : IsIso (ρ ∣_ (⟨({x} : Set Y)ᶜ,hx.isOpen_compl⟩ : Y.Opens)))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (P : D.StalkParameter x)
    (O : D.total.Opens) (member : D.ComparisonMember O)
    (ho : ∀ v, v ≠ x → D.special v ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s))
    (ht : P.parameter =
      D.total.presheaf.germ ⊤ (D.special x) trivial
        (D.morphism.appTop (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X)))
    (smooth : SmoothParameter K (D.ambientLocal x))
    (spaces : SingularReplacement ι F)
    (rrGeneric : surfaceEuler w (tangentSheaf w) =
      14 * surfaceEuler w (structureModule W) - 2 * euler4 spaces.generic)
    (rrResolved : surfaceEuler (ρ ≫ y) (tangentSheaf (ρ ≫ y)) =
      14 * surfaceEuler (ρ ≫ y) (structureModule Z) - 2 * euler4 spaces.resolved)
    (hf : FiniteHomology F) (h₄ : IsZero (RationalHomology.H F 4)) :
    let a₀ := algebraMap K (Y.presheaf.stalk x)
    let f := stalkBaseChangeStructure ρ x
    let S := logarithmicTangentSheaf (resolutionOver a₀ f) (lineIdeals C)
    let β : ℤ := Module.finrank K (liftingQuotient P.quotient P.parameter)
    β = (hDim a₀ f 1 S : ℤ) + M.matrixFramingSum + 2 * (euler4 F - 1) ∧
      0 < β ∧ β ≤ 2 * (euler4 F - 1) ∧ 1 < euler4 F ∧ ¬ IsDisk F := by
  letI : IsProper ρ := isProper_of_isProjectiveMorphism _ projective
  letI : Algebra.EssFiniteType K (Y.presheaf.stalk x) :=
    (P.jump hx O member ho hs P.parameter ht (Iso.refl _)).2.1
  have proj := Leray.stalkBaseChangeStructure_projective ρ x projective
  have iso := Leray.stalkBaseChangeStructure_isIso_punctured_of_isIso_away ρ x hx away
  obtain ⟨⟨eo⟩,⟨et⟩⟩ := Leray.giraud_edges y ρ x projective b a hx bir away H nodes rat P.central
  exact P.giraud_wahl b a proj iso H nodes rat hx O member ho hs ht smooth
    (ρ ≫ y) eo et spaces rrGeneric rrResolved hf h₄

/-- The projective obstruction with the numerical rationality check supplied
by a successful Laufer computation. -/
theorem no_qhd_giraud_of_projective_resolution
    (projective : IsProjectiveMorphism ρ)
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (hx : IsClosed ({x} : Set Y)) (bir : IsBirational ρ)
    (away : IsIso (ρ ∣_ (⟨({x} : Set Y)ᶜ,hx.isOpen_compl⟩ : Y.Opens)))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    {i : ι} {steps : List ι} (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : D.StalkParameter x)
    (O : D.total.Opens) (member : D.ComparisonMember O)
    (ho : ∀ v, v ≠ x → D.special v ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s))
    (ht : P.parameter =
      D.total.presheaf.germ ⊤ (D.special x) trivial
        (D.morphism.appTop (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X)))
    (smooth : SmoothParameter K (D.ambientLocal x))
    (spaces : SingularReplacement ι F)
    (rrGeneric : surfaceEuler w (tangentSheaf w) =
      14 * surfaceEuler w (structureModule W) - 2 * euler4 spaces.generic)
    (rrResolved : surfaceEuler (ρ ≫ y) (tangentSheaf (ρ ≫ y)) =
      14 * surfaceEuler (ρ ≫ y) (structureModule Z) - 2 * euler4 spaces.resolved)
    (disk : IsDisk F) : False := by
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  have rat := (M.rational_iff_runLaufer hc test).mpr rfl
  have result := P.giraud_wahl_of_projective projective b a hx bir away H nodes rat
    O member ho hs ht smooth spaces rrGeneric rrResolved disk.finite (disk.2 4 (by decide))
  exact result.2.2.2.2 disk

end QHD.StacksBridge
