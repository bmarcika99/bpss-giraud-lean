import QHD.Log.DivisorialLocalizations
import QHD.StacksBridge.TangentAction
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.Ideal.Height

/-! # The common field and the intrinsic local rings

All embeddings are germs at the same generic point. For an affine
containing x, its localization at the prime of x is the image of the
actual stalk in that field.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.CodimOne
open QHD.Numerical QHD.Log QHD.Log.Divisorial

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 300000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {U W : X.Opens}

theorem point_of_prime (hu : IsAffineOpen U) (q : PrimeSpectrum Γ(X,U)) :
    ∃ x : U, hu.primeIdealOf x = q :=
  (ConcreteCategory.bijective_of_isIso hu.isoSpec.hom.base).surjective q

theorem support_iff (I : X.IdealSheafData) (U : X.affineOpens) (x : U.val) :
    x.val ∈ I.support ↔ I.ideal U ≤ (U.property.primeIdealOf x).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) x.property,
    X.mem_zeroLocus_iff]
  constructor
  · intro h t ht
    by_contra hn
    exact h t ht ((U.property.mem_basicOpen_iff_notMem_primeIdealOf x t).mpr hn)
  · intro h t ht hx
    exact (U.property.mem_basicOpen_iff_notMem_primeIdealOf x t).mp hx (h ht)

theorem stalk_dimension (hu : IsAffineOpen U) (x : U) :
    ringKrullDim (X.presheaf.stalk x) = (hu.primeIdealOf x).asIdeal.height := by
  letI := hu.isLocalization_stalk x
  exact IsLocalization.AtPrime.ringKrullDim_eq_height (hu.primeIdealOf x).asIdeal
    (X.presheaf.stalk x)

variable [IsIntegral X]

def generic (X : Scheme.{u}) [IsIntegral X] (U : X.Opens) [Nonempty U] :
    Γ(X,U) →+* X.functionField := (X.germToFunctionField U).hom

theorem generic_res [Nonempty U] [Nonempty W] (h : W ≤ U) (z : Γ(X,U)) :
    generic X W (X.presheaf.map (homOfLE h).op z) = generic X U z :=
  X.presheaf.germ_res_apply (homOfLE h) (genericPoint X)
    (((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using ‹Nonempty W›)) z

theorem generic_injective (U : X.Opens) [Nonempty U] :
    Function.Injective (generic X U) :=
  X.germToFunctionField_injective U

theorem generic_fraction (hu : IsAffineOpen U) [Nonempty U] :
    letI := (generic X U).toAlgebra
    IsFractionRing Γ(X,U) X.functionField :=
  functionField_isFractionRing_of_isAffineOpen X U hu

theorem affine_normal (h : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (hu : IsAffineOpen U) [Nonempty U] : IsIntegrallyClosed Γ(X,U) := by
  apply IsIntegrallyClosed.of_localization_maximal
  intro p _ hp
  obtain ⟨x,hx⟩ := point_of_prime hu ⟨p,hp.isPrime⟩
  letI : IsLocalization.AtPrime (X.presheaf.stalk x) p := by
    have e := hu.isLocalization_stalk x
    rw [hx] at e
    exact e
  exact (h x).of_equiv
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv

abbrev globalGerm (X : Scheme.{u}) [IsIntegral X] : Γ(X,⊤) →+* X.functionField :=
  (X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def fieldAlgebra (ρ : K →+* A) (f : X ⟶ Spec (.of A)) : Algebra K X.functionField :=
  ((globalGerm X).comp ((baseRingHom A f).comp ρ)).toAlgebra

variable [Algebra K X.functionField]

def Coefficients (ρ : K →+* A) (f : X ⟶ Spec (.of A)) : Prop :=
  ∀ k, globalGerm X (baseRingHom A f (ρ k)) = algebraMap K X.functionField k

theorem fieldAlgebra_coefficients (ρ : K →+* A) (f : X ⟶ Spec (.of A)) :
    letI := fieldAlgebra ρ f
    Coefficients ρ f := fun _ => rfl

variable (h : Coefficients ρ f)

include h in
theorem constants (U : X.Opens) [Nonempty U] (k : K) :
    generic X U (scalars X U (baseRingHom A f (ρ k))) = algebraMap K X.functionField k := by
  rw [← h k]
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  exact generic_res (le_top : U ≤ ⊤) (baseRingHom A f (ρ k))

def ring (x : X) : Subalgebra K X.functionField where
  carrier := Set.range (algebraMap (X.presheaf.stalk x) X.functionField)
  zero_mem' := ⟨0,map_zero (algebraMap (X.presheaf.stalk x) X.functionField)⟩
  one_mem' := ⟨1,map_one (algebraMap (X.presheaf.stalk x) X.functionField)⟩
  add_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,map_add (algebraMap (X.presheaf.stalk x) X.functionField) a b⟩
  mul_mem' := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a*b,map_mul (algebraMap (X.presheaf.stalk x) X.functionField) a b⟩
  algebraMap_mem' k := by
    change ∃ b : X.presheaf.stalk x,
      algebraMap (X.presheaf.stalk x) X.functionField b = algebraMap K X.functionField k
    rw [← h k]
    letI : Nonempty (⊤ : X.Opens) := ⟨⟨x,trivial⟩⟩
    refine ⟨X.presheaf.germ ⊤ x trivial (baseRingHom A f (ρ k)),?_⟩
    exact X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial _

theorem atPoint (hu : IsAffineOpen U) [Nonempty U] (x : U) :
    AtPrime (generic X U) (hu.primeIdealOf x).asIdeal (ring h x.val) := by
  letI := hu.isLocalization_stalk x
  refine AtPrime.of_localization _ (X.presheaf.stalk x)
    (algebraMap (X.presheaf.stalk x) X.functionField)
    (IsFractionRing.injective _ _) ?_ (fun _ => Iff.rfl)
  intro z
  exact X.algebraMap_germ_eq_germToFunctionField x.property z

end QHD.StacksBridge.OpenCech.CodimOne
