import QHD.StacksBridge.PicardRestriction
import QHD.Log.LaurentDegree

/-! # The standard coordinate rings on the projective line

The polynomial variable on the first chart is X₁/X₀. We localize
the actual chart ring at this element and identify the two restriction
maps. On coefficients we use the structure morphism of the same Proj
as in EmbeddedLine.scalars.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.ProjectiveChart Stacks.PicardUFD Stacks.ProjectiveSpace.Cohomology
open LaurentPolynomial

universe u

namespace QHD.StacksBridge.LineCoordinates

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable (K : Type u) [Field K]

abbrev chart (i : Fin 2) : (pLine K).Opens :=
  Proj.basicOpen (Stacks.ProjectiveCohomology.polyGrading K 1) (MvPolynomial.X i)

abbrev restrict {U V : (pLine K).Opens} (h : U ≤ V) : Γ(pLine K,V) →+* Γ(pLine K,U) :=
  ((pLine K).presheaf.map (homOfLE h).op).hom

abbrev scalar (U : (pLine K).Opens) : K →+* Γ(pLine K,U) :=
  (restrict K (show U ≤ ⊤ from le_top)).comp (coeffToGlobalSections K 1)

theorem restrict_scalar {U V : (pLine K).Opens} (h : U ≤ V) (c : K) :
    restrict K h (scalar K V c) = scalar K U c := by
  change (pLine K).presheaf.map (homOfLE h).op
    ((pLine K).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (coeffToGlobalSections K 1 c)) = _
  rw [← CommRingCat.comp_apply,← Functor.map_comp] <;> rfl

def oneVar : Polynomial K ≃+* MvPolynomial (Fin 1) K :=
  (MvPolynomial.uniqueAlgEquiv K (Fin 1)).symm.toRingEquiv

theorem oneVar_C (c : K) : oneVar K (Polynomial.C c) = MvPolynomial.C c := by
  change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (default : Fin 1))
    (Polynomial.C c) = _
  rw [Polynomial.eval₂_C]

theorem oneVar_X : oneVar K Polynomial.X = MvPolynomial.X (0 : Fin 1) := by
  change Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (default : Fin 1))
    (Polynomial.X : Polynomial K) = _
  rw [Polynomial.eval₂_X] <;> exact congrArg MvPolynomial.X (Subsingleton.elim _ _)

def poly (i : Fin 2) : Polynomial K ≃+* Γ(pLine K,chart K i) :=
  (oneVar K).trans (sectionsChartEquiv K (n := 1) i)

theorem poly_C (i : Fin 2) (c : K) :
    poly K i (Polynomial.C c) = scalar K (chart K i) c := by
  change sectionsChartEquiv K (n := 1) i (oneVar K (Polynomial.C c)) = _
  rw [oneVar_C]
  symm
  refine Subtype.ext (funext fun x => HomogeneousLocalization.val_injective _ ?_)
  refine Eq.trans
    (Stacks.AlgebraicGeometry.ProjEulerSequence.projToSpecCoeff_appTop_val K 1 c x.val) ?_
  rw [sectionsChartEquiv_C_apply,← Localization.mk_one_eq_algebraMap] <;> rfl

def firstRing : Polynomial K ≃+* ChartRing K 1 0 :=
  (oneVar K).trans (chartRingEquiv K (n := 1) 0)

theorem firstRing_X : firstRing K Polynomial.X = ratio K (n := 1) 0 1 := by
  change chartRingEquiv K (n := 1) 0 (oneVar K Polynomial.X) = _
  rw [oneVar_X,chartRingEquiv_X] <;> rfl

theorem map_powers :
    (Submonoid.powers (Polynomial.X : Polynomial K)).map (firstRing K).toMonoidHom =
      Submonoid.powers (ratio K (n := 1) 0 1) := by
  rw [Submonoid.map_powers]
  exact congrArg Submonoid.powers (firstRing_X K)

/-- The map on the localization uses the actual restriction from the first chart. -/
def laurent : LaurentPolynomial K ≃+* Γ(pLine K,chart K 0 ⊓ chart K 1) :=
  (IsLocalization.ringEquivOfRingEquiv (LaurentPolynomial K) (OverlapRing K 1 0 1)
    (firstRing K) (map_powers K)).trans (sectionsInfEquiv K (n := 1) 0 1)

abbrev leftRes := restrict K (inf_le_left : chart K 0 ⊓ chart K 1 ≤ chart K 0)
abbrev rightRes := restrict K (inf_le_right : chart K 0 ⊓ chart K 1 ≤ chart K 1)

theorem laurent_left (p : Polynomial K) :
    laurent K p.toLaurent = leftRes K (poly K 0 p) := by
  have he := IsLocalization.ringEquivOfRingEquiv_eq (S := LaurentPolynomial K)
    (Q := OverlapRing K 1 0 1) (j := firstRing K) (map_powers K) p
  exact (congrArg (sectionsInfEquiv K (n := 1) 0 1) he).trans
    (sectionsInfEquiv_algebraMap K (n := 1) 0 1 (oneVar K p))

/-- The two variables are inverse sections on the same intersection. -/
theorem inverse_variables :
    leftRes K (poly K 0 Polynomial.X) * rightRes K (poly K 1 Polynomial.X) = 1 := by
  let W := chart K 0 ⊓ chart K 1
  have h₀ : W ≤ chart K 0 := inf_le_left
  have h₁ : W ≤ chart K 1 := inf_le_right
  have e₀ : leftRes K (poly K 0 Polynomial.X) =
      ratioSection K (n := 1) (-1) 0 1 h₀ h₁ := by
    change leftRes K (sectionsChartEquiv K (n := 1) 0 (oneVar K Polynomial.X)) = _
    rw [oneVar_X]
    exact Subtype.ext (funext fun x =>
      sectionsChartEquiv_X_apply K (n := 1) 0 0 h₀ h₁ x)
  have e₁ : rightRes K (poly K 1 Polynomial.X) =
      ratioSection K (n := 1) (-1) 1 0 h₁ h₀ := by
    change rightRes K (sectionsChartEquiv K (n := 1) 1 (oneVar K Polynomial.X)) = _
    rw [oneVar_X]
    exact Subtype.ext (funext fun x =>
      sectionsChartEquiv_X_apply K (n := 1) 1 0 h₁ h₀ x)
  rw [e₀,e₁]
  exact ratioSection_mul K (n := 1) (-1) 0 1 h₀ h₁

theorem laurent_right_X :
    laurent K (invert (Polynomial.X : Polynomial K).toLaurent) =
      rightRes K (poly K 1 Polynomial.X) := by
  have he := inverse_variables K
  rw [← laurent_left] at he
  have hi : laurent K (invert (Polynomial.X : Polynomial K).toLaurent) *
      laurent K (Polynomial.X : Polynomial K).toLaurent = 1 := by
    rw [← map_mul,Polynomial.toLaurent_X,invert_T,← T_add,neg_add_cancel,T_zero,map_one]
  exact left_inv_eq_right_inv hi he

theorem laurent_right (p : Polynomial K) :
    laurent K (invert p.toLaurent) = rightRes K (poly K 1 p) := by
  have hc (c : K) : laurent K (invert (Polynomial.C c).toLaurent) =
      rightRes K (poly K 1 (Polynomial.C c)) := by
    rw [Polynomial.toLaurent_C,invert_C,← Polynomial.toLaurent_C,laurent_left,poly_C,poly_C]
    exact (restrict_scalar K (inf_le_left : chart K 0 ⊓ chart K 1 ≤ chart K 0) c).trans
      (restrict_scalar K (inf_le_right : chart K 0 ⊓ chart K 1 ≤ chart K 1) c).symm
  refine p.induction_on' ?_ ?_
  · intro p q hp hq
    simp only [map_add,hp,hq]
  · intro n c
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,hc,laurent_right_X]

end QHD.StacksBridge.LineCoordinates

#print axioms QHD.StacksBridge.LineCoordinates.poly_C
#print axioms QHD.StacksBridge.LineCoordinates.laurent_left
#print axioms QHD.StacksBridge.LineCoordinates.laurent_right
