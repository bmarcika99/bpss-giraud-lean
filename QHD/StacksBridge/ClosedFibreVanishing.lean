import QHD.StacksBridge.ProjectiveResolutionCover
import StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoverVanishing.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import StacksFrontier.AlgebraicGeometry.IdealPowerSmul.Coherence
import StacksFrontier.AlgebraicGeometry.IdealPowerMultipleComparison.Basic

/-!
# Higher coherent cohomology on a projective local resolution

Replacement for the unverified earlier module importing GeneralDimensionAux.
A two-affine cover gives vanishing in degrees at least two by Stacks 01XI.
No spectral-space Grothendieck vanishing or formal-geometry limit comparison
is required for this step.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions Stacks.Algebraization
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

/-- Actual cohomology of a separated scheme covered by two affine opens. -/
theorem isZero_cohomology_of_two_affine_cover {X : Scheme.{u}} [X.IsSeparated]
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) (hp : 2 ≤ p) :
    IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).obj F) := by
  let W : Fin 2 → X.Opens := fun j => if j = 0 then U else V
  have hW : ∀ j, IsAffineOpen (W j) := by
    intro j
    by_cases hj : j = 0 <;> simp [W, hj, hU, hV]
  have hcov : (⨆ j, W j) = ⊤ := by
    apply le_antisymm le_top
    rw [← hUV]
    refine sup_le ?_ ?_
    · exact le_iSup_of_le (0 : Fin 2) (by simp [W])
    · exact le_iSup_of_le (1 : Fin 2) (by simp [W])
  exact (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
    (R := X.ringCatSheaf) (U := ⊤) p F).mpr
    (Stacks.Cohomology.AffineCover.isZero_cohomology_of_finite_affine_cover
      X W hW hcov F p hp)

/-- The vanishing needed in the QHD proof, proved using the projective
embedding rather than Grothendieck vanishing on general spectral spaces. -/
theorem isZero_cohomology_two_le_of_projective {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [IsProper f] (hproj : HasProjectiveEmbedding A X)
    (hdim : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) (hp : 2 ≤ p) :
    IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).obj F) := by
  have hsep : IsSeparated (f ≫ terminal.from (Spec (.of A))) := inferInstance
  rw [terminal.comp_from] at hsep
  have : X.IsSeparated := ⟨hsep⟩
  obtain ⟨U, V, hU, hV, hUV⟩ := exists_two_affine_projective_resolution_cover f hproj hdim
  exact isZero_cohomology_of_two_affine_cover U V hU hV hUV F p hp

/-- The ideal-power submodule of a coherent module on a locally Noetherian
scheme is coherent. This is unchanged from the earlier draft. -/
theorem coherent_ideal_power_multiple {X : Scheme.{u}} [IsLocallyNoetherian X]
    (J : X.IdealSheafData) (n : ℕ) (F : X.Modules) [F.IsCoherent] :
    (idealPowerMultiple J n F).toSheafOfModules.IsCoherent := by
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  exact Stacks.AlgebraicGeometry.IdealPowerSmul.isCoherent_of_isQuasicoherent_submodule F
    (idealPowerMultiple J n F)
    (Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J n F)

/-- The H^2 terms in the exceptional restriction sequences vanish. -/
theorem ideal_power_h2_zero {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (J : X.IdealSheafData) (n : ℕ) (F : X.Modules) [F.IsCoherent]
    (hproj : HasProjectiveEmbedding A X)
    (hdim : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ ((1 : ℕ) : WithBot ℕ∞)) :
    IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived 2).obj
      (idealPowerMultiple J n F).toSheafOfModules) := by
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  have hqc := Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J n F
  have := hqc
  exact isZero_cohomology_two_le_of_projective f hproj hdim
    (idealPowerMultiple J n F).toSheafOfModules 2 le_rfl

end QHD.StacksBridge

#print axioms QHD.StacksBridge.isZero_cohomology_of_two_affine_cover
#print axioms QHD.StacksBridge.isZero_cohomology_two_le_of_projective
#print axioms QHD.StacksBridge.coherent_ideal_power_multiple
#print axioms QHD.StacksBridge.ideal_power_h2_zero
