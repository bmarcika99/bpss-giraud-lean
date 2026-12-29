import QHD.StacksBridge.OpenSectionsBasic

/-! # Dimension shifting with the module-valued connecting map

The chosen injective embedding need not be functorial. For any sheaf
map we make one comparison of the two short exact sequences.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.AffineBase Stacks.Cohomology.FormalFunctions

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {F G : X.Modules}

/-- The global-sections functor with its module-carrier universe fixed to the
scheme universe.  Keeping this alias explicit prevents later derived-functor
applications from leaving the `ModuleCat` carrier universe unconstrained. -/
abbrev sectionsModuleFunctor (Y : Scheme.{u}) : Y.Modules ⥤ ModuleCat.{u} Γ(Y, ⊤) :=
  Stacks.Cohomology.AffineBase.moduleGlobalSections Y

abbrev HOne (F : X.Modules) : ModuleCat.{u} Γ(X, ⊤) :=
  ((sectionsModuleFunctor X).rightDerived 1).obj F

abbrev onHOne (φ : F ⟶ G) : HOne F →ₗ[Γ(X, ⊤)] HOne G :=
  (((sectionsModuleFunctor X).rightDerived 1).map φ).hom

abbrev bundle (F : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

theorem bundle_exact (F : X.Modules) : (bundle F).ShortExact :=
  ShortComplex.shortExact_mk_cokernel_π (Injective.ι F)

def ladder (φ : F ⟶ G) : bundle F ⟶ bundle G := by
  let b := Injective.factorThru (φ ≫ Injective.ι G) (Injective.ι F)
  have he : Injective.ι F ≫ b = φ ≫ Injective.ι G := Injective.comp_factorThru _ _
  have hz : Injective.ι F ≫ b ≫ cokernel.π (Injective.ι G) = 0 := by
    rw [← Category.assoc,he,Category.assoc,cokernel.condition,comp_zero]
  let c := cokernel.desc (Injective.ι F) (b ≫ cokernel.π (Injective.ι G)) hz
  exact ShortComplex.homMk (S₁ := bundle F) (S₂ := bundle G) φ b c he.symm
    (cokernel.π_desc (Injective.ι F) (b ≫ cokernel.π (Injective.ι G)) hz).symm

theorem ladder_left (φ : F ⟶ G) : (ladder φ).τ₁ = φ := rfl

variable {S T : ShortComplex X.Modules}

/-- Degree-zero derived global sections, in the same explicitly fixed
`ModuleCat` universe as `HOne`. -/
abbrev HZero (F : X.Modules) : ModuleCat.{u} Γ(X, ⊤) :=
  ((sectionsModuleFunctor X).rightDerived 0).obj F

/-- The canonical degree-zero identification, expressed as a linear equivalence.
Using the equivalence directly avoids asking typeclass inference to reconstruct
`Epi` and `Mono` in a universe-polymorphic `ModuleCat`. -/
abbrev toZeroEquiv (F : X.Modules) :
    Γ(F, ⊤) ≃ₗ[Γ(X, ⊤)] HZero F :=
  ((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.app F).toLinearEquiv.symm

theorem toZeroEquiv_map (φ : F ⟶ G) (x : Γ(F, ⊤)) :
    toZeroEquiv G (φ.app ⊤ x) =
      ((sectionsModuleFunctor X).rightDerived 0).map φ (toZeroEquiv F x) := by
  change ((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.inv.app G).hom
      (φ.app ⊤ x) =
    (((sectionsModuleFunctor X).rightDerived 0).map φ).hom
      (((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.inv.app F).hom x)
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.inv.naturality φ)) x

def shift (h : S.ShortExact) : Γ(S.X₃, ⊤) →ₗ[Γ(X, ⊤)] HOne S.X₁ :=
  ((cohomologyDeltaFunctor X).δ h 0).hom.comp (toZeroEquiv S.X₃).toLinearMap

theorem shift_apply (h : S.ShortExact) (x : Γ(S.X₃, ⊤)) :
    shift h x = (cohomologyDeltaFunctor X).δ h 0 (toZeroEquiv S.X₃ x) := rfl

theorem shift_natural (h : S.ShortExact) (k : T.ShortExact) (e : S ⟶ T) (x : Γ(S.X₃, ⊤)) :
    shift k (e.τ₃.app ⊤ x) = onHOne e.τ₁ (shift h x) := by
  rw [shift_apply, shift_apply, toZeroEquiv_map]
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((cohomologyDeltaFunctor X).δ_naturality h k e 0)) (toZeroEquiv S.X₃ x)

theorem shift_kernel (h : S.ShortExact) (x : Γ(S.X₃, ⊤)) :
    shift h x = 0 ↔ ∃ z : Γ(S.X₂, ⊤), S.g.app ⊤ z = x := by
  have he : Function.Exact
      (((sectionsModuleFunctor X).rightDerived 0).map S.g).hom
      ((cohomologyDeltaFunctor X).δ h 0).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((cohomologyDeltaFunctor X).exact_δ₁ h 0)
  refine (he (toZeroEquiv S.X₃ x)).trans ?_
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (toZeroEquiv S.X₂).surjective y
    exact ⟨z, (toZeroEquiv S.X₃).injective ((toZeroEquiv_map S.g z).trans hy)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨toZeroEquiv S.X₂ z, (toZeroEquiv_map S.g z).symm⟩

theorem shift_onto (h : S.ShortExact) [Injective S.X₂] :
    Function.Surjective (shift h) := by
  have he : Function.Exact
      ((cohomologyDeltaFunctor X).δ h 0).hom
      (((sectionsModuleFunctor X).rightDerived 1).map S.f).hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      ((cohomologyDeltaFunctor X).exact_δ₂ h 0)
  have hz : Subsingleton ↑(HOne S.X₂) := ModuleCat.subsingleton_of_isZero
    ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).isZero_rightDerived_obj_injective_succ 0 S.X₂)
  intro x
  have hv : onHOne S.f x = 0 := hz.elim _ _
  obtain ⟨y,hy⟩ := (he x).mp hv
  obtain ⟨z, rfl⟩ := (toZeroEquiv S.X₃).surjective y
  exact ⟨z,hy⟩

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.shift_kernel
#print axioms QHD.StacksBridge.OpenCech.shift_natural
#print axioms QHD.StacksBridge.OpenCech.shift_onto
