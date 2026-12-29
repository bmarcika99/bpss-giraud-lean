import QHD.Deformation.DefectSupport
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.Algebra.Module.FinitePresentation

/-! # Specialization of the relative tangent module

For a principal regular special fibre, reduction of vertical derivations
has kernel exactly t times the module of vertical derivations. In
particular its image is not an extra choice of a module on the fibre:
it is the base change of the relative tangent module.
-/

noncomputable section

open scoped TensorProduct

namespace QHD.Deformation

universe u

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {pi : B →ₐ[K] A} {t : B}

def verticalDerivations (K : Type u) [Field K] {B : Type u}
    [CommRing B] [Algebra K B] (t : B) : Submodule B (Derivation K B B) where
  carrier := {D | D t = 0}
  zero_mem' := rfl
  add_mem' := by
    intro D E hD hE
    change D t + E t = 0
    rw [hD,hE,add_zero]
  smul_mem' := by
    intro b D hD
    change b * D t = 0
    rw [hD,mul_zero]

namespace SpecialFibre

variable (P : SpecialFibre pi t)

def reduceVerticalDerivation (D : verticalDerivations K t) : Derivation K A A :=
  Classical.choose (P.reduce D.val (by rw [show D.val t = 0 from D.property,map_zero]))

@[simp] theorem reduceVerticalDerivation_apply (D : verticalDerivations K t) (b : B) :
    P.reduceVerticalDerivation D (pi b) = pi (D.val b) :=
  Classical.choose_spec (P.reduce D.val (by rw [show D.val t = 0 from D.property,map_zero])) b

def verticalReduction : verticalDerivations K t →ₛₗ[pi.toRingHom] verticalSubmodule P.onto t where
  toFun D := ⟨P.reduceVerticalDerivation D, D.val,D.property,P.reduceVerticalDerivation_apply D⟩
  map_add' D E := by
    apply Subtype.ext
    apply Derivation.ext
    intro a
    obtain ⟨b,rfl⟩ := P.onto a
    change P.reduceVerticalDerivation (D+E) (pi b) =
      P.reduceVerticalDerivation D (pi b) + P.reduceVerticalDerivation E (pi b)
    rw [reduceVerticalDerivation_apply,reduceVerticalDerivation_apply,reduceVerticalDerivation_apply]
    exact map_add pi _ _
  map_smul' b D := by
    apply Subtype.ext
    apply Derivation.ext
    intro a
    obtain ⟨z,rfl⟩ := P.onto a
    change P.reduceVerticalDerivation (b • D) (pi z) =
      pi b * P.reduceVerticalDerivation D (pi z)
    rw [reduceVerticalDerivation_apply,reduceVerticalDerivation_apply]
    exact map_mul pi _ _

@[simp] theorem verticalReduction_apply (D : verticalDerivations K t) (b : B) :
    (P.verticalReduction D).val (pi b) = pi (D.val b) :=
  P.reduceVerticalDerivation_apply D b

theorem verticalReduction_surjective : Function.Surjective P.verticalReduction := by
  intro d
  obtain ⟨D,hD,hr⟩ := d.property
  refine ⟨⟨D,hD⟩,?_⟩
  apply Subtype.ext
  apply Derivation.ext
  intro a
  obtain ⟨b,rfl⟩ := P.onto a
  rw [P.verticalReduction_apply,hr]

theorem verticalReduction_eq_zero (D : verticalDerivations K t) :
    P.verticalReduction D = 0 ↔ ∃ E : verticalDerivations K t, D = t • E := by
  constructor
  · intro h
    have hz (b : B) : pi (D.val b) = 0 := by
      rw [← P.verticalReduction_apply D b,h] <;> rfl
    obtain ⟨E,hE⟩ := P.divide D.val hz
    have ht : E t = 0 := by
      apply P.regular
      change t * E t = t * 0
      rw [hE,show D.val t = 0 from D.property,mul_zero]
    refine ⟨⟨E,ht⟩,?_⟩
    apply Subtype.ext
    apply Derivation.ext
    intro b
    exact (hE b).symm
  · rintro ⟨E,rfl⟩
    rw [map_smulₛₗ]
    change pi t • P.verticalReduction E = 0
    rw [P.closed,zero_smul]

/-- The canonical scalar extension is an isomorphism. The equation on
pure tensors specifies the isomorphism, rather than just its existence
as an abstract module isomorphism. -/
theorem vertical_specialization :
    letI : Algebra B A := pi.toRingHom.toAlgebra
    ∃ e : A ⊗[B] verticalDerivations K t ≃ₗ[A] verticalSubmodule P.onto t,
      ∀ D, e ((1 : A) ⊗ₜ[B] D) = P.verticalReduction D := by
  letI : Algebra B A := pi.toRingHom.toAlgebra
  let V := verticalDerivations K t
  let N := verticalSubmodule P.onto t
  letI : Module B N := Module.compHom N pi.toRingHom
  letI : IsScalarTower B A N := ⟨fun b a n => by
    change (pi b * a) • n = pi b • a • n
    exact mul_smul _ _ _⟩
  let r : V →ₗ[B] N :=
    { toFun := P.verticalReduction
      map_add' := P.verticalReduction.map_add
      map_smul' := fun b D => P.verticalReduction.map_smulₛₗ b D }
  let f : A ⊗[B] V →ₗ[A] N := (TensorProduct.isBaseChange B V A).lift r
  have hf (D : V) : f ((1 : A) ⊗ₜ[B] D) = P.verticalReduction D :=
    IsBaseChange.lift_eq _ _ _
  have hs : Function.Surjective (fun D : V => (1 : A) ⊗ₜ[B] D) :=
    TensorProduct.mk_surjective B V A P.onto
  have hi : Function.Injective f := by
    apply (LinearMap.ker_eq_bot.mp ?_)
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨D,rfl⟩ := hs z
    have hD : P.verticalReduction D = 0 := by
      rw [← hf]
      exact LinearMap.mem_ker.mp hz
    obtain ⟨E,rfl⟩ := (P.verticalReduction_eq_zero D).mp hD
    apply (Submodule.mem_bot _).mpr
    change (1 : A) ⊗ₜ[B] (t • E) = 0
    have ht : t • (1 : A) = 0 := by
      rw [Algebra.smul_def]
      change pi t * 1 = 0
      rw [P.closed,zero_mul]
    rw [← TensorProduct.smul_tmul t (1 : A) E,ht,TensorProduct.zero_tmul]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨D,rfl⟩ := P.verticalReduction_surjective y
    exact ⟨(1 : A) ⊗ₜ[B] D,hf D⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hi,hsurj⟩,hf⟩

end SpecialFibre

section Flat

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
    [Algebra R B] [Module.Flat R B]

/-- No projectivity of the relative tangent module over the total ring
is needed. Flatness over the one-dimensional regular base follows by
checking torsion on the values of a derivation. -/
theorem relative_derivations_flat : Module.Flat R (Derivation R B B) := by
  letI : Module.IsTorsionFree R (Derivation R B B) := ⟨fun r hr D E h => by
    apply Derivation.ext
    intro b
    exact Module.Flat.isSMulRegular_of_isRegular (M := B) hr
      (congrArg (fun d : Derivation R B B => d b) h)⟩
  infer_instance

/-- Finite presentation of the relative tangent module on a Noetherian
chart follows from finite generation of its cotangent module. -/
theorem relative_derivations_finitePresentation [IsNoetherianRing B]
    [Module.Finite B (KaehlerDifferential R B)] :
    Module.FinitePresentation B (Derivation R B B) := by
  letI : Module.Finite B (Derivation R B B) :=
    Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation R B)
  exact Module.finitePresentation_of_finite B (Derivation R B B)

end Flat

section PolynomialBase

variable [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]

/-- The vertical module is exactly the relative tangent module over the
polynomial parameter line. The proof uses the universal property of
K[X], not a smoothness hypothesis on the total space. -/
def polynomialRelativeDerivations : Derivation (Polynomial K) B B ≃ₗ[B]
    verticalDerivations K (algebraMap (Polynomial K) B Polynomial.X) := by
  let t := algebraMap (Polynomial K) B Polynomial.X
  let f : Derivation (Polynomial K) B B →ₗ[B] verticalDerivations K t :=
    { toFun := fun D => ⟨D.restrictScalars K,by
        change D (algebraMap (Polynomial K) B Polynomial.X) = 0
        exact D.map_algebraMap _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective f
  refine ⟨?_,?_⟩
  · intro D E h
    apply Derivation.ext
    intro b
    exact congrArg (fun d : verticalDerivations K t => d.val b) h
  · intro D
    have hmap : IsScalarTower.toAlgHom K (Polynomial K) B = Polynomial.aeval t := by
      apply Polynomial.algHom_ext
      simp [t]
    have hz (p : Polynomial K) : D.val (algebraMap (Polynomial K) B p) = 0 := by
      change D.val ((IsScalarTower.toAlgHom K (Polynomial K) B) p) = 0
      rw [hmap,Derivation.map_aeval,show D.val t = 0 from D.property,smul_zero]
    let l : B →ₗ[Polynomial K] B :=
      { toFun := D.val
        map_add' := D.val.map_add
        map_smul' := by
          intro p b
          change D.val (p • b) = p • D.val b
          simp only [Algebra.smul_def]
          simp only [Derivation.leibniz,hz,smul_eq_mul,mul_zero,add_zero] }
    let E : Derivation (Polynomial K) B B := Derivation.mk' l D.val.leibniz
    refine ⟨E,?_⟩
    apply Subtype.ext
    apply Derivation.ext
    intro b
    rfl

/-- The actual relative derivations specialize to the vertical image,
with the evaluation rule that is needed for compatibility on overlaps. -/
theorem SpecialFibre.polynomial_relative_specialization
    (P : SpecialFibre pi (algebraMap (Polynomial K) B Polynomial.X)) :
    letI : Algebra B A := pi.toRingHom.toAlgebra
    ∃ e : A ⊗[B] Derivation (Polynomial K) B B ≃ₗ[A]
        verticalSubmodule P.onto (algebraMap (Polynomial K) B Polynomial.X),
      ∀ (D : Derivation (Polynomial K) B B) (b : B),
        (e ((1 : A) ⊗ₜ[B] D)).val (pi b) = pi (D b) := by
  letI : Algebra B A := pi.toRingHom.toAlgebra
  obtain ⟨e,he⟩ := P.vertical_specialization
  let e₀ : A ⊗[B] Derivation (Polynomial K) B B ≃ₗ[A]
      A ⊗[B] verticalDerivations K (algebraMap (Polynomial K) B Polynomial.X) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl A A)
      (polynomialRelativeDerivations (K := K) (B := B))
  refine ⟨e₀.trans e,?_⟩
  intro D b
  change (e (e₀ ((1 : A) ⊗ₜ[B] D))).val (pi b) = pi (D b)
  have h₀ : e₀ ((1 : A) ⊗ₜ[B] D) = (1 : A) ⊗ₜ[B]
      polynomialRelativeDerivations (K := K) (B := B) D := by simp [e₀]
  rw [h₀,he,P.verticalReduction_apply] <;> rfl

end PolynomialBase

end QHD.Deformation

#print axioms QHD.Deformation.SpecialFibre.verticalReduction_eq_zero
#print axioms QHD.Deformation.SpecialFibre.vertical_specialization
#print axioms QHD.Deformation.relative_derivations_flat
#print axioms QHD.Deformation.polynomialRelativeDerivations

#print axioms QHD.Deformation.relative_derivations_finitePresentation
#print axioms QHD.Deformation.SpecialFibre.polynomial_relative_specialization
