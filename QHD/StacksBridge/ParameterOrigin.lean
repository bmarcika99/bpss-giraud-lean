import QHD.StacksBridge.PrincipalFibreGeometry
import QHD.StacksBridge.AffineParameterDefect
import Mathlib.Algebra.Polynomial.Div

/-! # A marked origin on a localization of the affine line -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open QHD.StacksBridge.OpenCech QHD.Deformation
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000

variable {K : Type u} [Field K] {S : Scheme.{u}}
    [Algebra K Γ(S,⊤)] [Algebra (Polynomial K) Γ(S,⊤)]

/-- Coordinate data on the base only. -/
structure ParameterOrigin (g : Spec (.of K) ⟶ S) where
  denominators : Submonoid (Polynomial K)
  localized : IsLocalization denominators Γ(S,⊤)
  constants : ∀ k, g.appTop (algebraMap K Γ(S,⊤) k) = (Scheme.ΓSpecIso (.of K)).inv k
  origin : g.appTop (algebraMap (Polynomial K) Γ(S,⊤) Polynomial.X) = 0

namespace ParameterOrigin

variable {g : Spec (.of K) ⟶ S} (o : ParameterOrigin g)

include o in
theorem closed [IsAffine S] : IsClosedImmersion g := by
  apply IsClosedImmersion.of_surjective_of_isAffine
  intro r
  obtain ⟨k,rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2 r
  exact ⟨_,o.constants k⟩

include o in
theorem coordinate_ne_zero [Nontrivial Γ(S,⊤)] :
    algebraMap (Polynomial K) Γ(S,⊤) Polynomial.X ≠ 0 := by
  letI := o.localized
  intro h
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff o.denominators Γ(S,⊤) _).mp h
  have he := (mul_eq_zero.mp hs).resolve_right Polynomial.X_ne_zero
  have hu := IsLocalization.map_units Γ(S,⊤) s
  rw [he,map_zero] at hu
  exact not_isUnit_zero hu

include o in
theorem kernel [IsScalarTower K (Polynomial K) Γ(S,⊤)] :
    RingHom.ker g.appTop.hom =
      Ideal.span {algebraMap (Polynomial K) Γ(S,⊤) Polynomial.X} := by
  letI := o.localized
  let j := algebraMap (Polynomial K) Γ(S,⊤)
  have hc (k : K) : j (Polynomial.C k) = algebraMap K Γ(S,⊤) k :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) Γ(S,⊤) k).symm
  have hzero : g.appTop.hom (j Polynomial.X) = 0 := o.origin
  apply le_antisymm
  · intro r hr
    change g.appTop.hom r = 0 at hr
    obtain ⟨⟨f,s⟩,hs⟩ := IsLocalization.surj o.denominators r
    change r * j s.val = j f at hs
    have hz : g.appTop.hom (j f) = 0 := by rw [← hs,map_mul,hr,zero_mul]
    have hconst : g.appTop.hom (j (Polynomial.C (f.coeff 0))) = 0 := by
      have hf : Polynomial.X * f.divX + Polynomial.C (f.coeff 0) = f := by
        rw [Polynomial.X_mul_divX_add]
      have he := congrArg (fun z => g.appTop.hom (j z)) hf
      change g.appTop.hom (j (Polynomial.X * f.divX + Polynomial.C (f.coeff 0))) = g.appTop.hom (j f) at he
      rwa [map_add,map_mul,map_add,map_mul,hzero,zero_mul,zero_add,hz] at he
    have hk : f.coeff 0 = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).1
      have hconst' :
          g.appTop.hom (algebraMap K Γ(S,⊤) (f.coeff 0)) =
            g.appTop.hom (algebraMap K Γ(S,⊤) 0) := by
        rw [hc] at hconst
        calc
          g.appTop.hom (algebraMap K Γ(S,⊤) (f.coeff 0)) = 0 := hconst
          _ = g.appTop.hom (algebraMap K Γ(S,⊤) 0) := by simp
      simpa only [o.constants] using hconst'
    obtain ⟨b,hb⟩ := Polynomial.X_dvd_iff.mpr hk
    rw [Ideal.mem_span_singleton]
    refine ⟨IsLocalization.mk' Γ(S,⊤) b s,(IsLocalization.map_units Γ(S,⊤) s).mul_left_inj.mp ?_⟩
    change r * j s.val = j Polynomial.X * IsLocalization.mk' Γ(S,⊤) b s *
      algebraMap (Polynomial K) Γ(S,⊤) s.val
    rw [hs,hb,map_mul,mul_assoc,IsLocalization.mk'_spec]
  · apply Ideal.span_le.mpr
    intro z hz
    have ez : z = algebraMap (Polynomial K) Γ(S,⊤) Polynomial.X := Set.mem_singleton_iff.mp hz
    rw [ez]
    exact RingHom.mem_ker.mpr hzero

include o in
theorem chart_essFiniteType [IsAffine S] [IsScalarTower K (Polynomial K) Γ(S,⊤)]
    {X : Scheme.{u}} (p : X ⟶ S) [LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U)
    [Algebra K Γ(X,U)] (coeff : ∀ k, algebraMap K Γ(X,U) k =
      (p.appLE ⊤ U le_top).hom (algebraMap K Γ(S,⊤) k)) :
    Algebra.EssFiniteType K Γ(X,U) := by
  letI := o.localized
  letI : Algebra.EssFiniteType (Polynomial K) Γ(S,⊤) :=
    Algebra.EssFiniteType.of_isLocalization _ o.denominators
  letI : Algebra.EssFiniteType K Γ(S,⊤) := Algebra.EssFiniteType.comp K (Polynomial K) Γ(S,⊤)
  letI : Algebra Γ(S,⊤) Γ(X,U) := (p.appLE ⊤ U le_top).hom.toAlgebra
  letI : IsScalarTower K Γ(S,⊤) Γ(X,U) := IsScalarTower.of_algebraMap_eq coeff
  letI : Algebra.EssFiniteType Γ(S,⊤) Γ(X,U) := RingHom.essFiniteType_algebraMap.mp
    (p.finiteType_appLE (isAffineOpen_top S) hU le_top).essFiniteType
  exact Algebra.EssFiniteType.comp K Γ(S,⊤) Γ(X,U)

include o in
theorem chart_constants {X Y : Scheme.{u}} (i : Y ⟶ X) (p' : Y ⟶ Spec (.of K))
    (p : X ⟶ S) (h : IsPullback i p' p g) (U : X.Opens) (k : K) :
    i.app U ((p.appLE ⊤ U le_top) (algebraMap K Γ(S,⊤) k)) =
      (p'.appLE ⊤ (i ⁻¹ᵁ U) le_top) ((Scheme.ΓSpecIso (.of K)).inv k) := by
  have e : p.appLE ⊤ U le_top ≫ i.app U = g.appTop ≫ p'.appLE ⊤ (i ⁻¹ᵁ U) le_top := by
    rw [i.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
    change (i ≫ p).appLE ⊤ (i ⁻¹ᵁ U) le_top = _
    exact (congrArg (fun a : Y ⟶ S => a.appLE ⊤ (i ⁻¹ᵁ U) le_top) h.w).trans
      (Scheme.Hom.comp_appLE p' g ⊤ (i ⁻¹ᵁ U) le_top)
  rw [← CommRingCat.comp_apply,e,CommRingCat.comp_apply,o.constants]

end ParameterOrigin
end QHD.StacksBridge
