import QHD.StacksBridge.SmoothAnalyticSurface
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Regular functions detected by the complex points over the identity

On an affine open take the residue fields of all maximal ideals.
Their maps to ℂ extend the chosen structure map. Reducedness then
turns the intersection of the maximal ideals into the zero ideal.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000

theorem eq_zero_of_complex_characters {A : Type} [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] [_root_.IsReduced A] (a : A)
    (ha : ∀ φ : A →ₐ[ℂ] ℂ, φ a = 0) : a = 0 := by
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℂ)
  apply (Ideal.mem_bot : a ∈ (⊥ : Ideal A) ↔ a = 0).mp
  rw [← hJ.out Ideal.isRadical_bot, Ideal.jacobson, Ideal.mem_sInf]
  intro I hI
  letI : I.IsMaximal := hI.2
  letI : Field (A ⧸ I) := Ideal.Quotient.field I
  letI : Module.Finite ℂ (A ⧸ I) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ I)
  let ψ : (A ⧸ I) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply ψ.injective
  exact (ha (ψ.comp (Ideal.Quotient.mkₐ ℂ I))).trans (map_zero ψ).symm

variable {Y : Scheme.{0}} (r : Y ⟶ complexSpec) [LocallyOfFiniteType r]
  [AlgebraicGeometry.IsReduced Y] {U : Y.Opens}

theorem affine_zero_of_complex_values (hU : IsAffineOpen U) (s : Γ(Y,U))
    (hs : ∀ (x : Point r (𝟙 complexSpec)) (hx : center x ∈ U), value x.hom hx s = 0) :
    s = 0 := by
  let ρ : ℂ →+* Γ(Y,U) :=
    (r.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  letI : Algebra ℂ Γ(Y,U) := ρ.toAlgebra
  letI : Algebra.FiniteType ℂ Γ(Y,U) :=
    show ρ.FiniteType from
      (r.finiteType_appLE (isAffineOpen_top complexSpec) hU le_top).comp
        (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of ℂ)).inv.hom
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)
  apply eq_zero_of_complex_characters s
  intro φ
  have hb (a : Γ(complexSpec,⊤)) :
      φ.toRingHom (r.appLE ⊤ U le_top a) = constants (𝟙 complexSpec) a := by
    obtain ⟨z, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2 a
    rw [constants_identity]
    exact φ.commutes z
  obtain ⟨x, hx, e⟩ := point_of_character r (𝟙 complexSpec) hU φ.toRingHom hb
  exact (congrArg (fun g : Γ(Y,U) →+* ℂ => g s) e.symm).trans (hs x hx)

theorem regular_eq_of_complex_values (s t : Γ(Y,U))
    (h : ∀ (x : Point r (𝟙 complexSpec)) (hx : center x ∈ U),
      value x.hom hx s = value x.hom hx t) : s = t := by
  apply TopCat.Presheaf.IsSheaf.section_ext Y.sheaf.property
  intro y hy
  obtain ⟨W, hW, hyW, i⟩ := exists_isAffineOpen_mem_and_subset hy
  have j : W ≤ U := i
  refine ⟨W, j, hyW, sub_eq_zero.mp (affine_zero_of_complex_values r hW _ ?_)⟩
  intro x hx
  rw [map_sub]
  change value x.hom hx (Y.presheaf.map (homOfLE j).op s) -
    value x.hom hx (Y.presheaf.map (homOfLE j).op t) = 0
  exact sub_eq_zero.mpr ((value_res x.hom hx j s).trans
    ((h x (j hx)).trans (value_res x.hom hx j t).symm))

end QHD.StacksBridge.Analytification
