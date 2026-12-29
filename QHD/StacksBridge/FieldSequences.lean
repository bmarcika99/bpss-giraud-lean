import QHD.Geometry.ExactDimensions
import QHD.StacksBridge.CycleCohomologyLES

/-! The coefficient field acts through a specified homomorphism K → A.
Restriction of scalars preserves the functions in the long exact sequence.
No residue-field identification or finite dimension of H⁰(X,F) is needed. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge
open QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {K A : Type u} [Field K] [CommRing A] (ρ : K →+* A)
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

abbrev fieldH (p : ℕ) (F : X.Modules) : ModuleCat.{u} K :=
  (ModuleCat.restrictScalars ρ).obj (cohomologyOverBase A f p F)

abbrev fieldMap (p : ℕ) {F G : X.Modules} (j : F ⟶ G) :
    fieldH ρ f p F →ₗ[K] fieldH ρ f p G :=
  ((ModuleCat.restrictScalars ρ).map (cohomologyOverBaseMap A f p j)).hom

def fieldEquiv (p : ℕ) {F G : X.Modules} (e : F ≅ G) :
    fieldH ρ f p F ≃ₗ[K] fieldH ρ f p G :=
  ((ModuleCat.restrictScalars ρ).mapIso
    ((ModuleCat.restrictScalars (baseRingHom A f)).mapIso
      (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).mapIso e))).toLinearEquiv

def hDim (p : ℕ) (F : X.Modules) : ℕ := Module.finrank K (fieldH ρ f p F)

def fieldEuler (F : X.Modules) : ℤ := (hDim ρ f 0 F : ℤ) - hDim ρ f 1 F

def finite01 (F : X.Modules) : Prop :=
  FiniteDimensional K (fieldH ρ f 0 F) ∧ FiniteDimensional K (fieldH ρ f 1 F)

theorem hDim_iso (p : ℕ) {F G : X.Modules} (e : F ≅ G) :
    hDim ρ f p F = hDim ρ f p G := (fieldEquiv ρ f p e).finrank_eq

theorem fieldMap_composite (p : ℕ) {F G H : X.Modules}
    {a : F ⟶ G} {b : G ⟶ H} {c : F ⟶ H} (e : a ≫ b = c) (x : fieldH ρ f p F) :
    fieldMap ρ f p b (fieldMap ρ f p a x) = fieldMap ρ f p c x := by
  let D := ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p) ⋙
    ModuleCat.restrictScalars (baseRingHom A f) ⋙ ModuleCat.restrictScalars ρ
  change (D.map b).hom ((D.map a).hom x) = (D.map c).hom x
  have he : D.map a ≫ D.map b = D.map c := by rw [← Functor.map_comp, e]
  have hv := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 he) x
  simpa only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] using hv

/-- The empty cycle has ideal 1. Its inclusion into F is invertible
on every open, hence its quotient is zero. -/
theorem unit_twist_iso (F : X.Modules) [F.IsQuasicoherent] :
    IsIso (cycleTwistι 1 F) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have hV : V ≤ Stacks.LocalCohomology.idealComplement (1 : X.IdealSheafData) := by
    intro x _
    change x ∉ ((1 : X.IdealSheafData).support : Set X)
    simp
  have h := Stacks.AlgebraicGeometry.IdealPowerComparison.bijective_idealPowerMultiple_ι_app
    1 1 F hV
  rw [ConcreteCategory.isIso_iff_bijective]
  exact h

theorem unit_quotient_zero (F : X.Modules) [F.IsQuasicoherent] :
    IsZero (cycleQuotient 1 F) := by
  letI : IsIso (cycleTwistι 1 F) := unit_twist_iso F
  change IsZero (cokernel (cycleTwistι 1 F))
  exact (isZero_zero X.Modules).of_iso (cokernel.ofEpi (cycleTwistι 1 F))

theorem fieldH_zero (p : ℕ) {F : X.Modules} (h : IsZero F) :
    Subsingleton (fieldH ρ f p F) := by
  have h' := ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).map_isZero h
  letI : (ModuleCat.restrictScalars (baseRingHom A f)).Additive := ⟨by intros; rfl⟩
  letI : (ModuleCat.restrictScalars ρ).Additive := ⟨by intros; rfl⟩
  have hA : IsZero (cohomologyOverBase A f p F) :=
    Functor.map_isZero (ModuleCat.restrictScalars (baseRingHom A f)) h'
  have hK : IsZero (fieldH ρ f p F) :=
    Functor.map_isZero (ModuleCat.restrictScalars ρ) hA
  exact ModuleCat.subsingleton_of_isZero hK

theorem finite01_zero {F : X.Modules} (h : IsZero F) :
    finite01 ρ f F ∧ hDim ρ f 0 F = 0 ∧ hDim ρ f 1 F = 0 := by
  letI h₀ : Subsingleton ↑(fieldH ρ f 0 F) := fieldH_zero ρ f 0 h
  letI h₁ : Subsingleton ↑(fieldH ρ f 1 F) := fieldH_zero ρ f 1 h
  letI f₀ : Finite ↑(fieldH ρ f 0 F) := Finite.of_subsingleton
  letI f₁ : Finite ↑(fieldH ρ f 1 F) := Finite.of_subsingleton
  unfold finite01 hDim
  exact ⟨⟨inferInstance, inferInstance⟩, Module.finrank_zero_iff.mpr h₀,
    Module.finrank_zero_iff.mpr h₁⟩

section Sequence

variable (T : ShortComplex X.Modules) (ht : T.ShortExact)

abbrev fieldDelta : fieldH ρ f 0 T.X₃ →ₗ[K] fieldH ρ f 1 T.X₁ :=
  ((ModuleCat.restrictScalars ρ).map (cycleConnecting f T ht 0)).hom

include ht

theorem field_exact (p : ℕ) : ExactAt (fieldMap ρ f p T.f) (fieldMap ρ f p T.g) :=
  exact_at_of_function (fun x => cycle_cohomology_exact_map f T ht p x)

theorem field_exact_left : ExactAt (fieldMap ρ f 0 T.g) (fieldDelta ρ f T ht) :=
  exact_at_of_function (fun x => cycle_cohomology_exact_δ₁ f T ht 0 x)

theorem field_exact_right : ExactAt (fieldDelta ρ f T ht) (fieldMap ρ f 1 T.f) :=
  exact_at_of_function (fun x => cycle_cohomology_exact_δ₂ f T ht 0 x)

theorem field_surjective (p : ℕ) (hz : Subsingleton (fieldH ρ f (p + 1) T.X₁)) :
    Function.Surjective (fieldMap ρ f p T.g) := by
  intro y
  have h : ((ModuleCat.restrictScalars ρ).map (cycleConnecting f T ht p)).hom y = 0 :=
    hz.elim _ _
  exact (cycle_cohomology_exact_δ₁ f T ht p y).mp h

theorem field_finite_middle (a : finite01 ρ f T.X₁) (c : finite01 ρ f T.X₃) :
    finite01 ρ f T.X₂ := by
  obtain ⟨a₀,a₁⟩ := a
  obtain ⟨c₀,c₁⟩ := c
  letI : FiniteDimensional K (fieldH ρ f 0 T.X₁) := a₀
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₁) := a₁
  letI : FiniteDimensional K (fieldH ρ f 0 T.X₃) := c₀
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₃) := c₁
  exact ⟨finite_middle (field_exact ρ f T ht 0), finite_middle (field_exact ρ f T ht 1)⟩

theorem field_dimensions (a : finite01 ρ f T.X₁) (b : finite01 ρ f T.X₂)
    (c : finite01 ρ f T.X₃) (surj : Function.Surjective (fieldMap ρ f 1 T.g)) :
    fieldEuler ρ f T.X₂ = fieldEuler ρ f T.X₁ + fieldEuler ρ f T.X₃ ∧
    hDim ρ f 0 T.X₂ ≤ hDim ρ f 0 T.X₁ + hDim ρ f 0 T.X₃ ∧
    hDim ρ f 1 T.X₂ ≤ hDim ρ f 1 T.X₁ + hDim ρ f 1 T.X₃ := by
  obtain ⟨a₀,a₁⟩ := a
  obtain ⟨b₀,b₁⟩ := b
  obtain ⟨c₀,c₁⟩ := c
  letI : FiniteDimensional K (fieldH ρ f 0 T.X₁) := a₀
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₁) := a₁
  letI : FiniteDimensional K (fieldH ρ f 0 T.X₂) := b₀
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₂) := b₁
  letI : FiniteDimensional K (fieldH ρ f 0 T.X₃) := c₀
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₃) := c₁
  exact finite_restriction_dimensions
    (fieldMap ρ f 0 T.f) (fieldMap ρ f 0 T.g) (fieldDelta ρ f T ht)
    (fieldMap ρ f 1 T.f) (fieldMap ρ f 1 T.g)
    (cycle_cohomology_h0_injective f T ht) (field_exact ρ f T ht 0)
    (field_exact_left ρ f T ht) (field_exact_right ρ f T ht) (field_exact ρ f T ht 1) surj

/-- The only finite global groups needed are in degree one. -/
theorem field_difference (a : FiniteDimensional K (fieldH ρ f 1 T.X₁))
    (b : FiniteDimensional K (fieldH ρ f 1 T.X₂)) (c : finite01 ρ f T.X₃)
    (surj : Function.Surjective (fieldMap ρ f 1 T.g)) :
    (hDim ρ f 1 T.X₁ : ℤ) - hDim ρ f 1 T.X₂ =
      fieldEuler ρ f T.X₃ - Module.finrank K (LinearMap.range (fieldMap ρ f 0 T.g)) := by
  obtain ⟨c₀,c₁⟩ := c
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₁) := a
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₂) := b
  letI : FiniteDimensional K (fieldH ρ f 0 T.X₃) := c₀
  letI : FiniteDimensional K (fieldH ρ f 1 T.X₃) := c₁
  have h := restriction_h1_difference (fieldMap ρ f 0 T.g) (fieldDelta ρ f T ht)
    (fieldMap ρ f 1 T.f) (fieldMap ρ f 1 T.g) (field_exact_left ρ f T ht)
    (field_exact_right ρ f T ht) (field_exact ρ f T ht 1) surj
  unfold fieldEuler hDim
  omega

end Sequence

end QHD.StacksBridge

#print axioms QHD.StacksBridge.fieldMap_composite
#print axioms QHD.StacksBridge.unit_twist_iso
#print axioms QHD.StacksBridge.unit_quotient_zero
#print axioms QHD.StacksBridge.finite01_zero
#print axioms QHD.StacksBridge.field_finite_middle
#print axioms QHD.StacksBridge.field_dimensions
#print axioms QHD.StacksBridge.field_difference
