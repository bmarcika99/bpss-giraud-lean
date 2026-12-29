import QHD.StacksBridge.ProperFiniteness
import StacksFrontier.AlgebraicGeometry.Cohomology.AffineBase
import StacksFrontier.AlgebraicGeometry.ProperCoherentFiniteType.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.ZeroDimensionalFibres

/-!
# First cohomology supported at the exceptional point

The localization argument is adapted from
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/DualizingDivisor/
FirstCohomologyTorsion.lean (AxiomMath/Stacks, pinned commit
0fda22615cc667db43a1f335ab21abba659c976e, Apache-2.0).
We use the zero-dimensional-fibre hypothesis directly, rather than importing
all the surface-modification machinery. The actual cohomology module is the
one used in QHD's formal-functions adapter, not an abstract isomorphic module
with an unspecified action.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.TopDegreeBaseChange
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

private theorem natDerived_of_intDerived {C D : Type*} [Category C] [Abelian C]
    [EnoughInjectives C] [Category D] [Abelian D] {_ : HasDerivedCategory C}
    {_ : HasDerivedCategory D} (F : C ⥤ D) [F.Additive] (n : ℕ) (Z : C) (P : D → Prop)
    (hP : ∀ {a b : D}, (a ≅ b) → P a → P b) (h : P ((F.rightDerivedPlus (n : ℤ)).obj Z)) :
    P ((F.rightDerived n).obj Z) :=
  hP ((Stacks.DerivedIndexing.rightDerivedIso F n).app Z).symm h

/- Localize the sections of R^1 f_* G at a non-exceptional prime. -/
set_option backward.isDefEq.respectTransparency false in
theorem sections_h1_torsion_at_prime {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (G : X.Modules) [G.IsQuasicoherent]
    (q : PrimeSpectrum A) (hdim : topologicalKrullDim (f.fiber q) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (s : (Stacks.Cohomology.sectionsFunctor (Spec (.of A)) ⊤).obj
      (((Scheme.Modules.pushforward f).rightDerived 1).obj G)) :
    ∃ a : A, a ∉ q.asIdeal ∧ (Scheme.ΓSpecIso (.of A)).inv a • s = 0 := by
  let R := ((Scheme.Modules.pushforward f).rightDerived 1).obj G
  have : R.IsQuasicoherent :=
    natDerived_of_intDerived (Scheme.Modules.pushforward f) 1 G
      (fun M : (Spec (.of A)).Modules => M.IsQuasicoherent)
      (fun e h => (SheafOfModules.isQuasicoherent (Spec (.of A)).ringCatSheaf).prop_of_iso e h)
      (ProperCoherentFiniteType.isQuasicoherent_rightDerivedPlus f G inferInstance 1)
  have hzero : IsZero (R.presheaf.stalk q) :=
    natDerived_of_intDerived (Scheme.Modules.pushforward f) 1 G
      (fun M : (Spec (.of A)).Modules => IsZero (M.presheaf.stalk q))
      (by
        intro M N e h
        have e' : N.presheaf ≅ M.presheaf :=
          (Scheme.Modules.toPresheaf (Spec (.of A))).mapIso e.symm
        let y : (Spec (.of A) : TopCat) := q
        have es : N.presheaf.stalk y ≅ M.presheaf.stalk y :=
          (TopCat.Presheaf.stalkFunctor Ab y).mapIso e'
        exact h.of_iso es)
      (isZero_stalk_rightDerivedPlus_of_fiber_dimension_le_zero f q hdim G 1 one_pos)
  have hU := isAffineOpen_top (Spec (.of A))
  have hyU : q ∈ (⊤ : (Spec (.of A)).Opens) := trivial
  have := Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ R hU hyU
  have hgerm : Stacks.ModuleStalkSpecialization.germₗ R hyU s =
      Stacks.ModuleStalkSpecialization.germₗ R hyU 0 :=
    (AddCommGrpCat.subsingleton_of_isZero hzero).elim _ _
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq
    (S := (hU.primeIdealOf ⟨q, hyU⟩).asIdeal.primeCompl) hgerm
  refine ⟨(Scheme.ΓSpecIso (.of A)).hom c, ?_, ?_⟩
  · have hcp : (c : Γ(Spec (.of A), ⊤)) ∉ (hU.primeIdealOf ⟨q, hyU⟩).asIdeal := c.property
    have hb := (hU.mem_basicOpen_iff_notMem_primeIdealOf ⟨q, hyU⟩
      (c : Γ(Spec (.of A), ⊤))).2 hcp
    rw [basicOpen_eq_of_affine'] at hb
    exact hb
  · rw [Iso.hom_inv_id_apply]
    rwa [smul_zero] at hc

/- Transport the localization result across the affine-base comparison
    and restriction of scalars. -/
set_option backward.isDefEq.respectTransparency false in
theorem h1_torsion_at_prime {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) [IsProper f] (G : X.Modules) [G.IsQuasicoherent]
    (q : PrimeSpectrum A) (hdim : topologicalKrullDim (f.fiber q) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (x : cohomologyOverBase A f 1 G) : ∃ a : A, a ∉ q.asIdeal ∧ a • x = 0 := by
  let psi := (Scheme.ΓSpecIso (.of A)).inv.hom
  let phi := ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom
  let e2 := ModuleCat.restrictScalarsComp'App psi f.appTop.hom phi rfl
    (((Stacks.Cohomology.sectionsFunctor X ⊤).rightDerived 1).obj G)
  let e3 := (ModuleCat.restrictScalars psi).mapIso
    ((Stacks.Cohomology.AffineBase.sectionsRightDerivedPushforwardIso f 1).app
      ⟨G, inferInstance⟩)
  let e : (cohomologyOverBase A f 1 G) ≃ₗ[A]
      ((ModuleCat.restrictScalars psi).obj
        ((Stacks.Cohomology.sectionsFunctor (Spec (.of A)) ⊤).obj
          (((Scheme.Modules.pushforward f).rightDerived 1).obj G))) :=
    (e2 ≪≫ e3).toLinearEquiv
  obtain ⟨a, ha, has⟩ := sections_h1_torsion_at_prime f G q hdim (e x)
  refine ⟨a, ha, e.injective ?_⟩
  have hz : a • e x = 0 := has
  exact (e.map_smul a x).trans (hz.trans e.map_zero.symm)

/-- For a proper morphism with zero-dimensional fibres off the closed point,
    the first coherent cohomology module satisfies the annihilator condition. -/
theorem h1_radical_annihilator {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (F : X.Modules) [F.IsCoherent]
    (hdim : ∀ q : PrimeSpectrum A, q ≠ IsLocalRing.closedPoint A →
      topologicalKrullDim (f.fiber q) ≤ ((0 : ℕ) : WithBot ℕ∞)) :
    IsLocalRing.maximalIdeal A ≤ (Module.annihilator A (cohomologyOverBase A f 1 F)).radical := by
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  have : Module.Finite A ↥(cohomologyOverBase A f 1 F) := proper_cohomology_finite A f F 1
  apply radical_annihilator_of_support
  exact support_of_punctured_torsion (fun q hq x => h1_torsion_at_prime f F q (hdim q hq) x)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.sections_h1_torsion_at_prime
#print axioms QHD.StacksBridge.h1_torsion_at_prime
#print axioms QHD.StacksBridge.h1_radical_annihilator
