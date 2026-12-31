import QHD.StacksBridge.GiraudCompactWahl
import QHD.StacksBridge.GiraudProjectiveComparison

/-! # The projective BPSS obstruction with the two Euler identities proved

The resolved surface and the smooth fibre enter through their structure
morphisms and the complex spaces attached to those morphisms. The
topological hypotheses specify the two pairs and their relative homology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.FormalFunctions

universe v

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech LogTangent
open QHD.Deformation.RationalHomology
open Analytification HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 740000

attribute [local instance_reducible] SurfaceData.ofProper SurfaceData.ofProperTangent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {K J : Type} [Field K] [CharZero K] [Field J] [Algebra K ℂ] [Algebra J ℂ]
    {Y Z W : Scheme.{0}} {y : Y ⟶ Spec (.of K)} {w : W ⟶ Spec (.of J)}
    [IsProper y] [LocallyOfFinitePresentation y] [IsProper w] [LocallyOfFinitePresentation w]
    {D : SurfaceFamily (SurfaceData.ofProperTangent y) (SurfaceData.ofProperTangent w)}
    {x : Y} [Algebra K (Y.presheaf.stalk x)]
    [Algebra K Γ(D.base,⊤)] [Algebra (Polynomial K) Γ(D.base,⊤)]
    [IsScalarTower K (Polynomial K) Γ(D.base,⊤)]
    [IsAffine D.base] [IsDedekindDomain Γ(D.base,⊤)] [IsLocallyNoetherian D.base]
    [Algebra K (D.ambientLocal x)]
    [Algebra (Polynomial K) (D.ambientLocal x)] [IsScalarTower K (Polynomial K) (D.ambientLocal x)]
    {ρ : Z ⟶ Y} [IsIntegral Y] [IsNormal Y] [IsIntegral Z]
    [Smooth (ρ ≫ y)] [GeometricallyConnected (ρ ≫ y)]
    [Smooth w] [GeometricallyConnected w]
    {C : ι → EmbeddedLine (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x)}
    {E F : TopCat.{0}}

/-- Wahl's equality and the strict Euler obstruction on the actual local
base change. The logarithmic term is the intrinsic normal kernel. -/
theorem SurfaceFamily.StalkParameter.giraud_wahl_of_projective_surfaces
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
    (projZ : IsProjectiveMorphism (ρ ≫ y))
    (dimZ : topologicalKrullDim Z = ((2 : ℕ) : WithBot ℕ∞))
    (projW : IsProjectiveMorphism w)
    (dimW : topologicalKrullDim W = ((2 : ℕ) : WithBot ℕ∞))
    (j : E ⟶ complexManifoldSpace (ρ ≫ y)) (l : F ⟶ complexManifoldSpace w)
    [CategoryTheory.Mono j] [CategoryTheory.Mono l]
    (divisor : Exceptional ι E) (exterior : ∀ n, relativeH j n ≃ₗ[ℚ] relativeH l n)
    (hf : FiniteHomology F) (h₄ : IsZero (RationalHomology.H F 4)) :
    let a₀ := algebraMap K (Y.presheaf.stalk x)
    let f := stalkBaseChangeStructure ρ x
    let S := logarithmicTangentSheaf (resolutionOver a₀ f) (lineIdeals C)
    let β : ℤ := Module.finrank K (liftingQuotient P.quotient P.parameter)
    β = (hDim a₀ f 1 S : ℤ) + M.matrixFramingSum + 2 * (euler4 F - 1) ∧
      0 < β ∧ β ≤ 2 * (euler4 F - 1) ∧ 1 < euler4 F ∧ ¬ IsDisk F := by
  obtain ⟨spaces,_,_,rrW,rrZ⟩ :=
    compact_comparisons_of_projective (ρ ≫ y) w projZ dimZ projW dimW j l divisor exterior
  exact SurfaceFamily.StalkParameter.giraud_wahl_of_projective
    (y := y) (w := w) (ρ := ρ) (D := D) (x := x) (C := C) (F := F)
    projective b a hx bir away H nodes rat P O member ho hs ht smooth spaces rrW rrZ hf h₄

/-- The projective obstruction with the numerical rationality check supplied
by a successful Laufer computation. -/
theorem no_qhd_giraud_of_projective_surfaces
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
    (projZ : IsProjectiveMorphism (ρ ≫ y))
    (dimZ : topologicalKrullDim Z = ((2 : ℕ) : WithBot ℕ∞))
    (projW : IsProjectiveMorphism w)
    (dimW : topologicalKrullDim W = ((2 : ℕ) : WithBot ℕ∞))
    (j : E ⟶ complexManifoldSpace (ρ ≫ y)) (l : F ⟶ complexManifoldSpace w)
    [CategoryTheory.Mono j] [CategoryTheory.Mono l]
    (divisor : Exceptional ι E) (exterior : ∀ n, relativeH j n ≃ₗ[ℚ] relativeH l n)
    (disk : IsDisk F) : False := by
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  have rat := (M.rational_iff_runLaufer hc test).mpr rfl
  have result := SurfaceFamily.StalkParameter.giraud_wahl_of_projective_surfaces
    (y := y) (w := w) (ρ := ρ) (D := D) (x := x) (C := C) (F := F)
    projective b a hx bir away H nodes rat P O member ho hs ht smooth
    projZ dimZ projW dimW j l divisor exterior disk.finite (disk.2 4 (by decide))
  exact result.2.2.2.2 disk

end QHD.StacksBridge
