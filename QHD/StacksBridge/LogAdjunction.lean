import QHD.StacksBridge.LineAdjunction
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-! # The logarithmic anticanonical line

Choose a representative of the class of −K_X − ∑ Eᵢ. Adjunction
determines its restriction to each component. The choice of a
representative makes no assumption on Picard torsion or divisibility.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open Stacks.Cohomology.FormalFunctions

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {E : ι → X.IdealSheafData} {Y : ι → EmbeddedLine ρ f}

abbrev resolutionOver (ρ : K →+* A) (f : X ⟶ Spec (.of A)) : X ⟶ Spec (.of K) :=
  f ≫ Spec.map (CommRingCat.ofHom ρ)

/-- The coefficient compatibility already recorded on an embedded
line says exactly that the immersion is over the base field. -/
theorem EmbeddedLine.over_field (C : EmbeddedLine ρ f) :
    C.j ≫ resolutionOver ρ f = projToSpecCoeff K 1 := by
  apply ext_of_isAffine
  apply (cancel_epi (Scheme.ΓSpecIso (.of K)).inv).mp
  unfold resolutionOver
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,← Category.assoc,← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]
  apply CommRingCat.hom_ext_iff.mpr
  exact C.scalars.symm

namespace CartierConfiguration

variable (D : CartierConfiguration Y E M)
    (invK : InvertibleLine (canonicalTwo (resolutionOver ρ f)))

def anticanonicalLogClass : X.picardGroup :=
  -(X.picardClass (canonicalTwo (resolutionOver ρ f)) invK) +
    -(D.cycleClass (fun _ => 1))

theorem reduced_degree (i : ι) :
    (Y i).degree (D.cycleClass (fun _ => 1)) = M.entry i i + (M.valency i : ℤ) := by
  rw [D.degree_cycleClass]
  apply Int.cast_injective (α := ℚ)
  calc
    (M.irow (fun _ => (1 : ℤ)) i : ℚ) =
        M.row (castCycle (fun _ => (1 : ℤ))) i :=
      (M.row_cast (fun _ => (1 : ℤ)) i).symm
    _ = M.row (fun _ => (1 : ℚ)) i := by
      apply congrArg (fun z : RCycle ι => M.row z i)
      funext j
      simp [castCycle]
    _ = ((M.entry i i + M.valency i : ℤ) : ℚ) := by
      rw [Int.cast_add]
      exact M.row_one i

include D in
theorem canonical_degree (i : ι) :
    (Y i).degree (X.picardClass (canonicalTwo (resolutionOver ρ f)) invK) =
      -M.entry i i + (-2) := by
  letI := D.cartier i
  have e := (Y i).adjunction (resolutionOver ρ f) (Y i).over_field invK (E i) (D.ideal i)
  exact e.trans (congrArg (fun z : ℤ => -z + (-2)) (D.matrix i i))

theorem anticanonicalLog_degree (i : ι) :
    (Y i).degree (D.anticanonicalLogClass invK) = logDegree M i := by
  unfold anticanonicalLogClass logDegree
  rw [map_add,map_neg,map_neg,D.canonical_degree invK,D.reduced_degree]
  ring

theorem exists_logLine :
    ∃ L : X.Modules, ∃ h : InvertibleLine L,
      X.picardClass L h = D.anticanonicalLogClass invK :=
  Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf
    (D.anticanonicalLogClass invK)

def logLine : X.Modules := Classical.choose (D.exists_logLine invK)

theorem logLine_inv : InvertibleLine (D.logLine invK) :=
  Classical.choose (Classical.choose_spec (D.exists_logLine invK))

theorem logLine_class :
    X.picardClass (D.logLine invK) (D.logLine_inv invK) = D.anticanonicalLogClass invK :=
  Classical.choose_spec (Classical.choose_spec (D.exists_logLine invK))

theorem logLine_coherent [IsLocallyNoetherian X] : (D.logLine invK).IsCoherent :=
  @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
    (D.logLine invK) (D.logLine_inv invK)

theorem logLine_zero [(D.logLine invK).IsCoherent] (i : ι) :
    Nonempty (onComponent E (D.logLine invK) 0 i ≅ (Y i).push (logDegree M i)) := by
  have e := (Y i).component_zero (E := E) (i := i) (D.ideal i) (D.logLine_inv invK)
  rw [D.logLine_class invK,D.anticanonicalLog_degree invK] at e
  exact e

end CartierConfiguration
end QHD.StacksBridge

#print axioms QHD.StacksBridge.EmbeddedLine.over_field
#print axioms QHD.StacksBridge.CartierConfiguration.canonical_degree
#print axioms QHD.StacksBridge.CartierConfiguration.anticanonicalLog_degree
#print axioms QHD.StacksBridge.CartierConfiguration.logLine_class
#print axioms QHD.StacksBridge.CartierConfiguration.logLine_zero
