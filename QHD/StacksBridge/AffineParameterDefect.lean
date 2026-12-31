import QHD.StacksBridge.DefectAtPoint
import QHD.Deformation.ParameterDerivations

/-! # The affine comparison over the actual parameter and residue fields -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open QHD.StacksBridge.OpenCech QHD.Deformation
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 500000

variable {K : Type u} [Field K] {X Y S : Scheme.{u}}

def fieldRebase (p : Y ⟶ Spec (.of K)) (V : Y.Opens)
    [Algebra K Γ(Y,V)] (base : OverBase (RingHom.id K) p V) :
    letI : Algebra Γ(Spec (.of K),⊤) Γ(Y,V) := (p.appLE ⊤ V le_top).hom.toAlgebra
    Derivation K Γ(Y,V) Γ(Y,V) ≃ₗ[Γ(Y,V)] Derivation Γ(Spec (.of K),⊤) Γ(Y,V) Γ(Y,V) := by
  letI : Algebra Γ(Spec (.of K),⊤) Γ(Y,V) := (p.appLE ⊤ V le_top).hom.toAlgebra
  exact changeConstants K Γ(Spec (.of K),⊤) Γ(Y,V) (Scheme.ΓSpecIso (.of K)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2 base

variable (i : Y ⟶ X) [IsClosedImmersion i] (p' : Y ⟶ Spec (.of K))
    (p : X ⟶ S) (g : Spec (.of K) ⟶ S) (h : IsPullback i p' p g)
    [IsAffine S] [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    [Algebra K Γ(S,⊤)] [Algebra (Polynomial K) Γ(S,⊤)]
    [IsScalarTower K (Polynomial K) Γ(S,⊤)] (H : Submonoid (Polynomial K))
    [IsLocalization H Γ(S,⊤)] {U : X.Opens} (hU : IsAffineOpen U)
    [Algebra K Γ(X,U)] [Algebra K Γ(Y,i ⁻¹ᵁ U)]

include H in
theorem affine_parameter_defect
    [CategoryTheory.Mono (relativeTangentBaseChangeMap i p' p g h)]
    (coeff : ∀ k, algebraMap K Γ(X,U) k =
      (p.appLE ⊤ U le_top).hom (algebraMap K Γ(S,⊤) k))
    (base : OverBase (RingHom.id K) p' (i ⁻¹ᵁ U))
    (q : Γ(X,U) →ₐ[K] Γ(Y,i ⁻¹ᵁ U)) (hq : ∀ b, q b = i.app U b)
    (onto : Function.Surjective q) :
    let V := i ⁻¹ᵁ U
    letI : Algebra Γ(Spec (.of K),⊤) Γ(Y,V) := (p'.appLE ⊤ V le_top).hom.toAlgebra
    let t := (p.appLE ⊤ U le_top).hom (algebraMap (Polynomial K) Γ(S,⊤) Polynomial.X)
    let c := relativeTangentBaseChangeMap i p' p g h
    ∃ a : defectModule onto t ≃ₗ[Γ(Y,V)] Γ(cokernel c,V),
      ∀ d, a ((verticalSubmodule onto t).mkQ d) =
        (cokernel.π c).app V ((relativeTangent_affine p' (hU.preimage i)
          (isAffineOpen_top _) le_top).symm (fieldRebase p' V base d)) := by
  let V := i ⁻¹ᵁ U
  letI : Algebra Γ(S,⊤) Γ(X,U) := (p.appLE ⊤ U le_top).hom.toAlgebra
  letI : IsScalarTower K Γ(S,⊤) Γ(X,U) := IsScalarTower.of_algebraMap_eq coeff
  letI : Algebra Γ(Spec (.of K),⊤) Γ(Y,V) := (p'.appLE ⊤ V le_top).hom.toAlgebra
  let t := (p.appLE ⊤ U le_top).hom (algebraMap (Polynomial K) Γ(S,⊤) Polynomial.X)
  let c := relativeTangentBaseChangeMap i p' p g h
  let N := verticalSubmodule onto t
  let L := affineLiftableDerivations i p' p g h hU (isAffineOpen_top _) le_top
  let j := fieldRebase p' V base
  have eq (d : Derivation K Γ(Y,V) Γ(Y,V)) : d ∈ N ↔ j d ∈ L := by
    have e := mem_affineLiftableDerivations i p' p g h hU (isAffineOpen_top S) le_top
      (isAffineOpen_top _) le_top (j d)
    refine Iff.trans ?_ e.symm
    have e' := relative_iff_vertical (R := Γ(S,⊤)) H q onto d
    refine e'.trans ?_
    simp only [hq] <;> exact Iff.rfl
  have he : N.map j.toLinearMap = L := by
    ext d
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (eq z).mp hz
    · intro hd
      exact ⟨j.symm d,(eq _).mpr (by rw [j.apply_symm_apply]; exact hd),j.apply_symm_apply d⟩
  obtain ⟨a,ha⟩ := affine_tangentDefect_equiv i p' p g h hU (isAffineOpen_top _) le_top
  let e := relativeTangent_affine p' (hU.preimage i) (isAffineOpen_top _) le_top
  refine ⟨(Submodule.Quotient.equiv N L j he).trans a,?_⟩
  intro d
  change a (L.mkQ (j d)) = (cokernel.π c).app V (e.symm (j d))
  have hz : a (L.mkQ (e (e.symm (j d)))) = (cokernel.π c).app V (e.symm (j d)) :=
    ha (e.symm (j d))
  rwa [e.apply_symm_apply] at hz

end QHD.StacksBridge
