import QHD.StacksBridge.ParameterOrigin

/-! # The parameter and the quotient map in the actual stalks -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open QHD.StacksBridge.OpenCech QHD.Deformation
open Stacks.Divisors Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.SurfaceFamily

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 440000

variable {K J : Type u} [Field K] [Field J] {Y : SurfaceData K} {W : SurfaceData J}
    (D : SurfaceFamily Y W) (x : Y.scheme)

abbrev ambientLocal := D.total.presheaf.stalk (D.special x)

variable [Algebra K Γ(D.base,⊤)] [Algebra (Polynomial K) Γ(D.base,⊤)]
    [Algebra K (Y.scheme.presheaf.stalk x)] [Algebra K (D.ambientLocal x)]

/-- Only compatibility of scalars. No choice of quotient or affine
neighbourhood and no conclusion about derivations is part of the data. -/
structure StalkParameter where
  point : ParameterOrigin D.specialPoint
  ambient : ∀ k, algebraMap K (D.ambientLocal x) k =
    D.total.presheaf.germ ⊤ (D.special x) trivial (D.morphism.appTop (algebraMap K Γ(D.base,⊤) k))
  central : ∀ k, algebraMap K (Y.scheme.presheaf.stalk x) k =
    Y.scheme.presheaf.germ ⊤ x trivial (baseRingHom K Y.base k)

namespace StalkParameter

variable {D x} (P : D.StalkParameter x)

def quotient : D.ambientLocal x →ₐ[K] Y.scheme.presheaf.stalk x where
  toRingHom := (D.special.stalkMap x).hom
  commutes' k := by
    change D.special.stalkMap x (algebraMap K (D.ambientLocal x) k) = _
    rw [P.ambient,P.central,Scheme.Hom.germ_stalkMap_apply]
    have he : D.morphism.appTop ≫ D.special.appTop =
        D.specialPoint.appTop ≫ Y.base.appTop := by
      rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop,D.specialSquare.w]
    have eq := congrArg (fun a : Γ(D.base,⊤) ⟶ Γ(Y.scheme,⊤) =>
      a (algebraMap K Γ(D.base,⊤) k)) he
    change D.special.appTop (D.morphism.appTop (algebraMap K Γ(D.base,⊤) k)) =
      Y.base.appTop (D.specialPoint.appTop (algebraMap K Γ(D.base,⊤) k)) at eq
    rw [P.point.constants] at eq
    exact congrArg (fun z => Y.scheme.presheaf.germ ⊤ x trivial z) eq

theorem quotient_apply (b : D.ambientLocal x) : P.quotient b = D.special.stalkMap x b := rfl

variable [IsScalarTower K (Polynomial K) Γ(D.base,⊤)]
    [IsAffine D.base] [IsDedekindDomain Γ(D.base,⊤)]

include P in
theorem cartier : IsEffectiveCartierDivisor D.special.ker := by
  letI := D.flat
  letI := P.point.closed
  exact cartier_of_principal_fibre D.special Y.base D.morphism D.specialPoint D.specialSquare
    _ P.point.coordinate_ne_zero P.point.kernel

include P in
theorem chart_data {U : D.total.Opens} (hU : IsAffineOpen U) (hu : D.special x ∈ U) :
    let V := D.special ⁻¹ᵁ U
    letI : Algebra K Γ(D.total,U) :=
      ((D.morphism.appLE ⊤ U le_top).hom.comp (algebraMap K Γ(D.base,⊤))).toAlgebra
    letI : Algebra K Γ(Y.scheme,V) := sectionAlgebra (RingHom.id K) Y.base V
    let t := (D.morphism.appLE ⊤ U le_top).hom (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X)
    ∃ q : Γ(D.total,U) →ₐ[K] Γ(Y.scheme,V),
      (∀ b, q b = D.special.app U b) ∧ SpecialFibre q t ∧
      Algebra.EssFiniteType K Γ(D.total,U) ∧ Algebra.EssFiniteType K Γ(Y.scheme,V) ∧
      (∀ k, algebraMap K (D.ambientLocal x) k =
        D.total.presheaf.germ U (D.special x) hu (algebraMap K Γ(D.total,U) k)) ∧
      (∀ k, algebraMap K (Y.scheme.presheaf.stalk x) k =
        Y.scheme.presheaf.germ V x hu (algebraMap K Γ(Y.scheme,V) k)) := by
  letI := D.flat
  letI := D.presented
  letI := P.point.closed
  let V := D.special ⁻¹ᵁ U
  letI : Algebra K Γ(D.total,U) :=
    ((D.morphism.appLE ⊤ U le_top).hom.comp (algebraMap K Γ(D.base,⊤))).toAlgebra
  letI : Algebra K Γ(Y.scheme,V) := sectionAlgebra (RingHom.id K) Y.base V
  let q : Γ(D.total,U) →ₐ[K] Γ(Y.scheme,V) :=
    { toRingHom := (D.special.app U).hom
      commutes' := P.point.chart_constants D.special Y.base D.morphism D.specialSquare U }
  have e := affine_specialFibre D.special Y.base D.morphism D.specialPoint D.specialSquare
    _ P.point.coordinate_ne_zero P.point.kernel hU q (fun _ => rfl)
  letI : Algebra.EssFiniteType K Γ(D.total,U) :=
    P.point.chart_essFiniteType D.morphism hU (fun _ => rfl)
  refine ⟨q,fun _ => rfl,e,inferInstance,Algebra.EssFiniteType.of_surjective q e.onto,?_,?_⟩
  · intro k
    rw [P.ambient]
    exact (D.total.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (D.special x) hu
      (D.morphism.appTop (algebraMap K Γ(D.base,⊤) k))).symm
  · intro k
    rw [P.central]
    exact (Y.scheme.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) x hu
      (baseRingHom K Y.base k)).symm

end StalkParameter
end QHD.StacksBridge.SurfaceFamily
