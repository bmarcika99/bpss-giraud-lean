import QHD.StacksBridge.ABCLogarithmicBound
import QHD.StacksBridge.ActualSmoothingComparison

/-! # Wahl's formula for the marked stalk with the geometric log tangent sheaf

Keep the fibre Euler characteristic free. The marked stalk supplies the
lifting quotient and its Euler jump. The two Leray edges, topological
replacement and surface Riemann--Roch identities remain explicit.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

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
    {Y Z W X : Scheme.{u}} {y : Y ⟶ Spec (.of K)} {w : W ⟶ Spec (.of J)}
    [IsProper y] [LocallyOfFinitePresentation y] [IsProper w] [LocallyOfFinitePresentation w]
    {D : SurfaceFamily (SurfaceData.ofProperTangent y) (SurfaceData.ofProperTangent w)}
    {x : Y} [Algebra K (Y.presheaf.stalk x)]
    [Algebra K Γ(D.base,⊤)] [Algebra (Polynomial K) Γ(D.base,⊤)]
    [IsScalarTower K (Polynomial K) Γ(D.base,⊤)]
    [IsAffine D.base] [IsDedekindDomain Γ(D.base,⊤)] [IsLocallyNoetherian D.base]
    [Algebra K (D.ambientLocal x)]
    [Algebra (Polynomial K) (D.ambientLocal x)] [IsScalarTower K (Polynomial K) (D.ambientLocal x)]
    {f : X ⟶ Spec (.of (Y.presheaf.stalk x))}
    {C : ι → EmbeddedLine (algebraMap K (Y.presheaf.stalk x)) f}
    {F : TopCat.{0}}

/-- The actual defect is positive and at most twice the reduced Euler
characteristic. The equality retains the BPSS logarithmic term. -/
theorem SurfaceFamily.StalkParameter.giraud_wahl
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum (Y.presheaf.stalk x)))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (P : D.StalkParameter x) (hx : IsClosed ({x} : Set Y))
    (O : D.total.Opens) (member : D.ComparisonMember O)
    (ho : ∀ v, v ≠ x → D.special v ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s))
    (ht : P.parameter =
      D.total.presheaf.germ ⊤ (D.special x) trivial
        (D.morphism.appTop (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X)))
    (smooth : SmoothParameter K (D.ambientLocal x))
    (z : Z ⟶ Spec (.of K)) [IsProper z] [LocallyOfFinitePresentation z]
    (lerayO : LerayEdge y z (structureModule Y) (structureModule Z)
      (fieldH (algebraMap K (Y.presheaf.stalk x)) f 1 (structureModule X)))
    (lerayT : LerayEdge y z (tangentSheaf y) (tangentSheaf z)
      (fieldH (algebraMap K (Y.presheaf.stalk x)) f 1
        (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x)) f))))
    (spaces : SingularReplacement ι F)
    (rrGeneric : surfaceEuler w (tangentSheaf w) =
      14 * surfaceEuler w (structureModule W) - 2 * euler4 spaces.generic)
    (rrResolved : surfaceEuler z (tangentSheaf z) =
      14 * surfaceEuler z (structureModule Z) - 2 * euler4 spaces.resolved)
    (hf : FiniteHomology F) (h₄ : IsZero (RationalHomology.H F 4)) :
    let ρ := algebraMap K (Y.presheaf.stalk x)
    let S := logarithmicTangentSheaf (resolutionOver ρ f) (lineIdeals C)
    let β : ℤ := Module.finrank K (liftingQuotient P.quotient P.parameter)
    β = (hDim ρ f 1 S : ℤ) + M.matrixFramingSum + 2 * (euler4 F - 1) ∧
      0 < β ∧ β ≤ 2 * (euler4 F - 1) ∧ 1 < euler4 F ∧ ¬ IsDisk F := by
  let ρ := algebraMap K (Y.presheaf.stalk x)
  let T := tangentSheaf (resolutionOver ρ f)
  let S := logarithmicTangentSheaf (resolutionOver ρ f) (lineIdeals C)
  let β : ℤ := Module.finrank K (liftingQuotient P.quotient P.parameter)
  obtain ⟨hb,ha,E,hfin,hjump⟩ := P.jump hx O member ho hs P.parameter ht (Iso.refl _)
  letI : Algebra.EssFiniteType K (D.ambientLocal x) := hb
  letI : Algebra.EssFiniteType K (Y.presheaf.stalk x) := ha
  letI : IsNoetherianRing (D.ambientLocal x) := Algebra.EssFiniteType.isNoetherianRing K _
  letI : IsNoetherianRing (Y.presheaf.stalk x) := Algebra.EssFiniteType.isNoetherianRing K _
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  letI : FiniteDimensional K (liftingQuotient P.quotient P.parameter) := hfin
  letI : Nontrivial (liftingQuotient P.quotient P.parameter) :=
    E.nontrivial_of_cover (singularFrame_of_ABC_resolution b a proj iso H rat) smooth.cover
  have pos : 0 < β := by
    obtain ⟨d,hd⟩ := exists_ne (0 : liftingQuotient P.quotient P.parameter)
    have hp : 0 < Module.finrank K (liftingQuotient P.quotient P.parameter) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨d,hd⟩
    change 0 < (Module.finrank K (liftingQuotient P.quotient P.parameter) : ℤ)
    exact_mod_cast hp
  have ratO := (resolution_rational_iff_cartier (H.family proj iso) H.configuration).mp rat
  obtain ⟨finO,eo⟩ := lerayO.euler (SurfaceData.ofProperTangent y).finiteO
    (SurfaceData.ofProperTangent z).finiteO
  letI : FiniteDimensional K (fieldH ρ f 1 (structureModule X)) := finO
  rw [Module.finrank_zero_iff.mpr ratO, Int.ofNat_zero, add_zero] at eo
  have et := (lerayT.euler (SurfaceData.ofProperTangent y).finiteT
    (SurfaceData.ofProperTangent z).finiteT).2
  have flatO : surfaceEuler w (structureModule W) = surfaceEuler y (structureModule Y) :=
    D.functions (Iso.refl _) (Iso.refl _)
  let rel := (Scheme.Modules.pullback D.special).obj D.relativeTangent
  obtain ⟨general⟩ := D.comparisonMember_tangent P.point O member hs
  have flatT : surfaceEuler y rel = surfaceEuler w (tangentSheaf w) :=
    D.equal_euler D.relativeTangent D.relativeTangent_presented D.relativeTangent_flat
      (Iso.refl rel) general
  let cmp : GlobalComparison (Fintype.card ι) (hDim ρ f 1 T) β := {
    tangentGeneric := surfaceEuler w (tangentSheaf w)
    tangentRelativeSpecial := surfaceEuler y rel
    tangentSpecial := surfaceEuler y (tangentSheaf y)
    tangentResolved := surfaceEuler z (tangentSheaf z)
    structureGeneric := surfaceEuler w (structureModule W)
    structureResolved := surfaceEuler z (structureModule Z)
    c2Generic := euler4 spaces.generic
    c2Resolved := euler4 spaces.resolved
    exceptionalEuler := (Fintype.card ι : ℤ) + 1
    fibreEuler := euler4 F
    flatTangent := flatT
    lifting := by rw [flatT]; exact hjump
    leray := eq_sub_iff_add_eq.mpr et.symm
    flatStructure := flatO.trans eo
    rrGeneric := rrGeneric
    rrResolved := rrResolved
    tree := rfl
    specialization := spaces.difference hf h₄ }
  obtain ⟨_,_,bound,normal⟩ := abc_logarithmic_cohomology b a proj iso H nodes rat
  have formula : β = (hDim ρ f 1 S : ℤ) + M.matrixFramingSum + 2 * (euler4 F - 1) :=
    wahl_formula M normal cmp
  have upper : β ≤ 2 * (euler4 F - 1) := formula.le.trans (add_le_of_nonpos_left bound)
  have gt : 1 < euler4 F := by omega
  exact ⟨formula,pos,upper,gt,fun disk => (ne_of_gt gt) disk.euler⟩

end QHD.StacksBridge
