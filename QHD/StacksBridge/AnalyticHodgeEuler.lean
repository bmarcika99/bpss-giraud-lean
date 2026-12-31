import QHD.StacksBridge.HypercohomologyEuler
import QHD.StacksBridge.GiraudRiemannRoch
import QHD.StacksBridge.ComparisonScalars

/-! # The Euler comparison needs only termwise coherent comparison

The comparison for Ωⁱ concerns ordinary coherent cohomology in degrees
q ≥ 0. No compatibility of the comparison maps with the differential
of the analytic complex has to be supplied. The algebraic input is
ordinary coherent cohomology, not algebraic de Rham hypercohomology.
In particular no Hodge or Serre duality theorem is imported here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom
open SurfaceRR
open Stacks.Cohomology.AffineBase Stacks.Cohomology.FormalFunctions
open scoped TensorProduct

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  {L : Type} [Field L] [Algebra K L] {V : TopCat.{0}}
  (O : Sheaf (Opens.grothendieckTopology V) CommRingCat.{0})
  (ρ : L →+* SectionRing (ringSheaf O) ⊤)

/-- The coherent GAGA input for the three sheaves of forms. The analytic
term of degree i is viewed as a complex with one term in degree i. -/
def FormsComparison (A : Resolution O) : Prop :=
  ∀ i : ℕ, i ≤ 2 → ∀ q : ℕ,
    Nonempty ((L ⊗[K] surfaceH p q (relativeDifferentialForms p i)) ≃ₗ[L]
      gradedGroups O ρ A i ((q : ℤ) + i))

variable [IsProper p] [Smooth p]

/-- A single analytic column has the signed coherent Euler characteristic.
Use the given termwise comparison directly, finiteness for proper coherent
cohomology, and Grothendieck vanishing above the surface dimension. -/
theorem analytic_column_euler
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (A : Resolution O) (gaga : FormsComparison p O ρ A)
    (i : ℕ) (hi : i ≤ 2) {F : X.Modules}
    (e : relativeDifferentialForms p i ≅ F) (hf : F.IsCoherent) :
    BoundedFour (gradedGroups O ρ A i) ∧
      euler (gradedGroups O ρ A i) = (-1 : ℤ)^i * surfaceEuler p F := by
  let B : ℤ → ModuleCat.{0} L := gradedGroups O ρ A i
  have rank (q : ℕ) : FiniteDimensional L (B ((q : ℤ) + i)) ∧
      Module.finrank L (B ((q : ℤ) + i)) = hDim (RingHom.id K) p q F := by
    letI : F.IsCoherent := hf
    letI := finiteDimensional_cohomologyOverField_of_isProper K p F q
    letI : FiniteDimensional K (surfaceH p q F) :=
      Module.Finite.equiv (overFieldIso p F q).toLinearEquiv
    let c := fieldEquiv (RingHom.id K) p q e
    have hfin : FiniteDimensional K (surfaceH p q (relativeDifferentialForms p i)) :=
      Module.Finite.equiv c.symm
    obtain ⟨a⟩ := gaga i hi q
    obtain ⟨hfin', hdim⟩ := extended_rank _ _ hfin a
    exact ⟨hfin', hdim.trans c.finrank_eq⟩
  have low (n : ℤ) (hn : n < i) : Subsingleton (B n) := by
    change Subsingleton (hypercohomology O (singlePlus O (A.obj.X i) i) n)
    exact ModuleCat.subsingleton_of_isZero
      (isZero_hypercohomology_singlePlus_of_lt O _ hn)
  have fin (n : ℤ) : FiniteDimensional L (B n) := by
    by_cases hn : n < i
    · letI := low n hn
      letI : Finite (B n) := Finite.of_subsingleton
      exact Module.Finite.of_finite
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = (q : ℤ) + i := ⟨(n - i).toNat, by omega⟩
    exact (rank q).1
  have vanish (n : ℤ) (hn : n < i ∨ 2 < n - i) : Subsingleton (B n) := by
    rcases hn with hn | hn
    · exact low n hn
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = (q : ℤ) + i := ⟨(n - i).toNat, by omega⟩
    have hz := isZero_cohomologyOverField_of_topologicalKrullDim_le K p F
      (d := 2) (i := q) hd (by omega)
    letI : Subsingleton (cohomologyOverField K p F q) :=
      ModuleCat.subsingleton_of_isZero hz
    have hzero : Module.finrank K (cohomologyOverField K p F q) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hr : hDim (RingHom.id K) p q F = 0 :=
      (overFieldIso p F q).toLinearEquiv.finrank_eq.symm.trans hzero
    letI := (rank q).1
    exact Module.finrank_zero_iff.mp ((rank q).2.trans hr)
  refine ⟨⟨fin, fun n hn => vanish n (by omega)⟩, ?_⟩
  change euler B = (-1 : ℤ)^i * surfaceEuler p F
  unfold euler surfaceEuler fieldEuler
  apply shifted_sum (dimAt B) (fun q => (hDim (RingHom.id K) p q F : ℤ)) i hi
  · intro n hn
    letI := fin n
    exact congrArg Int.ofNat (Module.finrank_zero_iff.mpr (vanish n hn))
  · intro q
    exact congrArg Int.ofNat (rank q).2

theorem analytic_euler (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (A : Resolution O) [A.obj.IsStrictlyGE 0]
    (ht : ∀ i : ℤ, 2 < i → IsZero (A.obj.X i))
    (gaga : FormsComparison p O ρ A) :
    BoundedFour (hypercohomologyK O ρ A) ∧ hodgeEuler p = euler (hypercohomologyK O ρ A) := by
  letI := cotangent_rank p eqd hd
  letI := det_rank p.relativeDifferentials
  let e₀ : relativeDifferentialForms p (0 : ℤ) ≅ structureModule X :=
    (_root_.SheafOfModules.algebras _ p.relativeDifferentials).exteriorPieceIso_zero
  let e₁ : relativeDifferentialForms p (1 : ℤ) ≅ p.relativeDifferentials :=
    Scheme.Modules.exteriorPowerOneIsoSelf p.relativeDifferentials
  let e₂ : relativeDifferentialForms p (2 : ℤ) ≅ canonicalTwo p := Iso.refl _
  have c₀ := analytic_column_euler p O ρ hd.le A gaga 0 (by decide) e₀ (unit_coherent p)
  have c₁ := analytic_column_euler p O ρ hd.le A gaga 1 (by decide) e₁
    (coherent p p.relativeDifferentials 2)
  have c₂ := analytic_column_euler p O ρ hd.le A gaga 2 (by decide) e₂
    (coherent p (det p.relativeDifferentials) 1)
  have hc : ∀ i : ℕ, i ≤ 2 → BoundedFour (gradedGroups O ρ A i) := by
    intro i hi
    interval_cases i
    · exact c₀.1
    · exact c₁.1
    · exact c₂.1
  have a := three_terms O ρ A ht hc
  refine ⟨a.1, ?_⟩
  rw [a.2, c₀.2, c₁.2, c₂.2]
  unfold hodgeEuler
  ring

end QHD.StacksBridge.HodgeComparison
