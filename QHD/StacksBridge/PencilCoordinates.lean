import QHD.StacksBridge.TraceCover
import StacksFrontier.AlgebraicGeometry.Blowup.ProjRegrading

/-! # Putting a pair of projective basic opens in standard coordinates

Substitute two independent linear forms and exhibit the inverse graded
substitution. The automorphism is over K. The intersection numbers are
recovered from the same quotient sheaves after reparametrization.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.Divisors
open Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.CartierTrace
open QHD.Numerical

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

private abbrev Poly (K : Type u) [Field K] := MvPolynomial (Fin 2) K

private def substAlg (a : Fin 2 → polyGrading K 1 1) : Poly K →ₐ[K] Poly K :=
  MvPolynomial.aeval (fun i => (a i).val)

private def substGraded (a : Fin 2 → polyGrading K 1 1) :
    polyGrading K 1 →+*ᵍ polyGrading K 1 where
  toRingHom := (substAlg a).toRingHom
  map_mem := by
    intro n p hp
    have h : p.IsHomogeneous n := hp
    have e : (substAlg a p).IsHomogeneous (1 * n) :=
      h.aeval (fun i => (a i).val) (fun i => (a i).property)
    rw [one_mul] at e
    exact e

private theorem subst_X (a : Fin 2 → polyGrading K 1 1) (i : Fin 2) :
    substAlg a (MvPolynomial.X i) = (a i).val := MvPolynomial.aeval_X _ _

private theorem subst_inverse (a b : Fin 2 → polyGrading K 1 1)
    (h : ∀ i, substAlg a (b i).val = MvPolynomial.X i) :
    (substGraded a).comp (substGraded b) = GradedRingHom.id (polyGrading K 1) := by
  have he : (substAlg a).comp (substAlg b) = AlgHom.id K (Poly K) := by
    apply MvPolynomial.algHom_ext
    intro i
    change substAlg a (substAlg b (MvPolynomial.X i)) = MvPolynomial.X i
    rw [subst_X,h]
  exact GradedRingHom.ext fun p => DFunLike.congr_fun he p

private theorem subst_over (a : Fin 2 → polyGrading K 1 1)
    (h : HomogeneousIdeal.irrelevant (polyGrading K 1) ≤
      (HomogeneousIdeal.irrelevant (polyGrading K 1)).map (substGraded a)) :
    Proj.map (substGraded a) h ≫ projToSpecCoeff K 1 = projToSpecCoeff K 1 := by
  let ψ := (GradedRing.projZeroRingHom' (polyGrading K 1)).comp (algebraMap K (Poly K))
  have hz (r : K) : ψ r = algebraMap K (polyGrading K 1 0) r := by
    have e := GradedRing.projZeroRingHom'_apply_coe (polyGrading K 1)
      (algebraMap K (polyGrading K 1 0) r)
    rw [SetLike.GradeZero.coe_algebraMap] at e
    exact e
  have eq : (substGraded a).gradedZeroRingHom.comp ψ = ψ := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply,hz]
    apply Subtype.ext
    exact (substAlg a).commutes r
  change _ ≫ (Proj.toSpecZero (polyGrading K 1) ≫ Spec.map (CommRingCat.ofHom ψ)) =
    Proj.toSpecZero (polyGrading K 1) ≫ Spec.map (CommRingCat.ofHom ψ)
  rw [← Category.assoc,Proj.map_toSpecZero,Category.assoc,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,eq]

/-- Pullback of the standard coordinates by this automorphism gives the
two forms in the original parametrization. -/
theorem pencil_coordinates {c d : K} (ne : c ≠ d) :
    ∃ e : pLine K ≅ pLine K, e.hom ≫ projToSpecCoeff K 1 = projToSpecCoeff K 1 ∧
      e.hom ⁻¹ᵁ LineCoordinates.chart K 0 = formOpen (pencil c) ∧
      e.hom ⁻¹ᵁ LineCoordinates.chart K 1 = formOpen (pencil d) := by
  let x : polyGrading K 1 1 :=
    ⟨MvPolynomial.X 0,Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 0⟩
  let y : polyGrading K 1 1 :=
    ⟨MvPolynomial.X 1,Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 1⟩
  let a : Fin 2 → polyGrading K 1 1 := fun i => if i = 0 then pencil c else pencil d
  let u := (c-d)⁻¹ • (y-x)
  let v := x + c • u
  let b : Fin 2 → polyGrading K 1 1 := fun i => if i = 0 then u else v
  have nc := sub_ne_zero.mpr ne
  have ax : substAlg a x.val = y.val - c • x.val := subst_X a 0
  have ay : substAlg a y.val = y.val - d • x.val := subst_X a 1
  have bx : substAlg b x.val = u.val := subst_X b 0
  have by' : substAlg b y.val = v.val := subst_X b 1
  have eu : u.val = (c-d)⁻¹ • (y.val - x.val) := rfl
  have ev : v.val = x.val + c • u.val := rfl
  have au : substAlg a u.val = x.val := by
    rw [eu,map_smul,map_sub,ay,ax,show y.val - d • x.val - (y.val - c • x.val) =
      (c-d) • x.val by rw [sub_smul]; abel,← mul_smul,inv_mul_cancel₀ nc,one_smul]
  have ab := subst_inverse a b (by
    intro i
    fin_cases i
    · exact au
    · change substAlg a v.val = y.val
      rw [ev,map_add,map_smul,ax,au,sub_add_cancel])
  have ba := subst_inverse b a (by
    intro i
    fin_cases i
    · change substAlg b (y.val - c • x.val) = x.val
      rw [map_sub,map_smul,by',bx,ev,add_sub_cancel_right]
    · change substAlg b (y.val - d • x.val) = y.val
      rw [map_sub,map_smul,by',bx,ev,add_sub_assoc,← sub_smul,eu,← mul_smul,
        mul_inv_cancel₀ nc,one_smul]
      abel)
  have ha := Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id ab
  have hb := Stacks.GradedRegrading.irrelevant_le_map_of_comp_eq_id ba
  letI : IsIso (Proj.map (substGraded a) ha) := Proj.isIso_map ha hb ba ab
  refine ⟨asIso (Proj.map (substGraded a) ha),subst_over a ha,?_,?_⟩
  · exact (Proj.map_preimage_basicOpen (substGraded a) ha (MvPolynomial.X 0)).trans
      (congrArg (Proj.basicOpen (polyGrading K 1)) (subst_X a 0))
  · exact (Proj.map_preimage_basicOpen (substGraded a) ha (MvPolynomial.X 1)).trans
      (congrArg (Proj.basicOpen (polyGrading K 1)) (subst_X a 1))

theorem adapt_line (L : EmbeddedLine ρ f) {c d : K} (ne : c ≠ d)
    {U V : X.Opens} (hu : L.j ⁻¹ᵁ U = formOpen (pencil c))
    (hv : L.j ⁻¹ᵁ V = formOpen (pencil d)) :
    ∃ L' : EmbeddedLine ρ f, L'.j.ker = L.j.ker ∧
      L'.j ⁻¹ᵁ U = LineCoordinates.chart K 0 ∧ L'.j ⁻¹ᵁ V = LineCoordinates.chart K 1 := by
  obtain ⟨e,he,h₀,h₁⟩ := pencil_coordinates ne
  have inv : e.inv ≫ projToSpecCoeff K 1 = projToSpecCoeff K 1 := by
    apply (cancel_epi e.hom).mp
    rw [e.hom_inv_id_assoc,he]
  have sc : e.inv.appTop.hom.comp (coeffScalar K 1) = coeffScalar K 1 := by
    have h := congrArg (fun m : pLine K ⟶ Spec (.of K) =>
      (Scheme.ΓSpecIso (.of K)).inv ≫ m.appTop) inv
    change (Scheme.ΓSpecIso (.of K)).inv ≫ (e.inv ≫ projToSpecCoeff K 1).appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (projToSpecCoeff K 1).appTop at h
    rw [Scheme.Hom.comp_appTop,← Category.assoc] at h
    exact CommRingCat.hom_ext_iff.mp h
  letI : IsClosedImmersion L.j := L.closed
  let L' : EmbeddedLine ρ f := {
    j := e.inv ≫ L.j
    closed := inferInstance
    scalars := by
      rw [Scheme.Hom.comp_appTop]
      exact sc.symm.trans (congrArg (fun φ => e.inv.appTop.hom.comp φ) L.scalars) }
  refine ⟨L',Scheme.Hom.ker_comp_of_isIso e.inv L.j,?_,?_⟩
  · change e.inv ⁻¹ᵁ (L.j ⁻¹ᵁ U) = _
    rw [hu,← h₀,← Scheme.Hom.comp_preimage,e.inv_hom_id] <;> rfl
  · change e.inv ⁻¹ᵁ (L.j ⁻¹ᵁ V) = _
    rw [hv,← h₁,← Scheme.Hom.comp_preimage,e.inv_hom_id] <;> rfl

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

/-- The degree of the negative Cartier twist is determined by the two
cohomology dimensions of its restriction. This avoids any choice of
linearization for the coordinate change. -/
theorem change_parameters [(structureModule X).IsCoherent] (D : CartierConfiguration Y E M)
    (Y' : ι → EmbeddedLine ρ f) (eq : ∀ i, (Y' i).j.ker = (Y i).j.ker) :
    CartierConfiguration Y' E M := by
  have hi (i : ι) := (eq i).trans (D.ideal i)
  refine ⟨hi,D.cartier,?_⟩
  intro i j
  letI := D.cartier j
  have inv : InvertibleLine (cartierNegativeTwist (E j)) :=
    isInvertible_negativeTwist_picard (E j)
  have e := (Y' i).component_iso (E := E) (i := i) (F := structureModule X)
    (W := basisCycle j) (hi i) (basisNegativeIso E j) inv
  have h : X.picardClass (cartierNegativeTwist (E j)) inv =
      -divisorClasses E D.cartier j := negativeTwistPicardClass_eq_neg (E j)
  rw [h,map_neg] at e
  obtain ⟨e'⟩ := e
  obtain ⟨e₀⟩ := D.single i j
  obtain ⟨_,h₀,h₁,_⟩ := IntrinsicIntersection.line_dimensions (Y i) _ e₀
  obtain ⟨_,h₀',h₁',_⟩ := IntrinsicIntersection.line_dimensions (Y' i) _ e'
  omega

end QHD.StacksBridge.OpenCech.CartierTrace
