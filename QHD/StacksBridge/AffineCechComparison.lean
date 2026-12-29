import QHD.StacksBridge.CechBoundary
import QHD.StacksBridge.AmbientCech

/-!
# Comparing ordinary affine coordinates with H¹

After restriction of scalars the same boundary works for any K-algebra
structure on the base. A flag is identified on the overlap by its
image in the ambient space of sections. No lift or higher-cohomology
map on a deeper twist is supplied as input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    (ρ : K →+* A) (f : X ⟶ Spec (.of A))

abbrev fieldSections (F : X.Modules) (U : X.Opens) : ModuleCat.{u} K :=
  (ModuleCat.restrictScalars ρ).obj
    ((ModuleCat.restrictScalars (baseRingHom A f)).obj (sections F U))

def sectionMap {F G : X.Modules} (U : X.Opens) (φ : F ⟶ G) :
    fieldSections ρ f F U →ₗ[K] fieldSections ρ f G U :=
  ((ModuleCat.restrictScalars ρ).map
    ((ModuleCat.restrictScalars (baseRingHom A f)).map
      ((ModuleCat.restrictScalars (scalars X U)).map ((ev X U).map φ)))).hom

def fieldBoundary (B : Cover X) (F : X.Modules) :
    fieldSections ρ f F B.over →ₗ[K] fieldH ρ f 1 F :=
  ((ModuleCat.restrictScalars ρ).map
    ((ModuleCat.restrictScalars (baseRingHom A f)).map
      (ModuleCat.ofHom (boundary B F)))).hom

theorem fieldBoundary_kernel (B : Cover X) (F : X.Modules)
    (x : fieldSections ρ f F B.over) :
    fieldBoundary ρ f B F x = 0 ↔ Difference B F x :=
  boundary_kernel B F x

theorem fieldBoundary_onto (B : Cover X) (F : X.Modules) [F.IsQuasicoherent] :
    Function.Surjective (fieldBoundary ρ f B F) :=
  fun y => boundary_onto B F y

theorem fieldBoundary_natural (B : Cover X) {F G : X.Modules} (φ : F ⟶ G)
    (x : fieldSections ρ f F B.over) :
    fieldMap ρ f 1 φ (fieldBoundary ρ f B F x) =
      fieldBoundary ρ f B G (sectionMap ρ f B.over φ x) :=
  (boundary_natural B φ x).symm

/-- Identify a cut with the source of a monomorphism, using just the
image criterion. The resulting lift need not be chosen in coordinates. -/
theorem cut_equiv {P Q Y : ModuleCat.{u} K} (D : Submodule K P)
    (e : P ≃ₗ[K] Q) (m : Y →ₗ[K] Q) (hm : Function.Injective m)
    (test : ∀ x, x ∈ D ↔ ∃ y, m y = e x) :
    ∃ b : D ≃ₗ[K] Y, ∀ x : D, m (b x) = e x := by
  let j := e.symm.toLinearMap.comp m
  have hj (y : Y) : e (j y) = m y := e.apply_symm_apply _
  let k := j.codRestrict D (fun y => (test _).mpr ⟨y,(hj y).symm⟩)
  have hk : Function.Bijective k := by
    constructor
    · intro a b hab
      have h : j a = j b := congrArg Subtype.val hab
      apply hm
      exact (hj a).symm.trans ((congrArg e h).trans (hj b))
    · intro x
      obtain ⟨y,hy⟩ := (test x).mp x.property
      refine ⟨y,Subtype.ext (show j y = x.val from ?_)⟩
      exact e.injective ((hj y).trans hy)
  let b := LinearEquiv.ofBijective k hk
  refine ⟨b.symm,fun x => ?_⟩
  have h : j (b.symm x) = x.val := congrArg Subtype.val (b.apply_symm_apply x)
  exact (hj _).symm.trans (congrArg e h)

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {U V : CycleFlag ι K}

/-- The two degrees of the affine cover in ordinary section coordinates.
The chart order is U minus V. Only the overlap needs a description of
the subspaces with extra vanishing. -/
structure SectionModel (E : ι → X.IdealSheafData) (F : X.Modules)
    (W : ICycle ι) (B : Cover X) (δ : FlagMap U V) where
  pair : U.space ≃ₗ[K] (fieldSections ρ f (twisted E F W) B.U ×
    fieldSections ρ f (twisted E F W) B.V)
  overlap : V.space ≃ₗ[K] fieldSections ρ f (twisted E F W) B.over
  difference : ∀ x, overlap (δ.map x) =
    res (twisted E F W) B.l (pair x).1 - res (twisted E F W) B.r (pair x).2
  image : ∀ D, 0 ≤ D → ∀ x, x ∈ V.cut D ↔
    ∃ y, sectionMap ρ f B.over
      (cycleTwistι (integralCycleIdeal E D) (twisted E F W)) y = overlap x

variable {ρ f} {E : ι → X.IdealSheafData} {F : X.Modules}
    {W : ICycle ι} {B : Cover X} {δ : FlagMap U V}

theorem SectionModel.exact (C : SectionModel ρ f E F W B δ) :
    Function.Exact δ.map ((fieldBoundary ρ f B (twisted E F W)).comp C.overlap.toLinearMap) := by
  intro x
  change fieldBoundary ρ f B (twisted E F W) (C.overlap x) = 0 ↔ ∃ y, δ.map y = x
  rw [fieldBoundary_kernel]
  constructor
  · rintro ⟨a,b,he⟩
    obtain ⟨y,hy⟩ := C.pair.surjective (a,b)
    refine ⟨y,C.overlap.injective ?_⟩
    rw [C.difference,hy]
    exact he
  · rintro ⟨y,rfl⟩
    exact ⟨(C.pair y).1,(C.pair y).2,(C.difference y).symm⟩

def SectionModel.ambient [F.IsCoherent] (C : SectionModel ρ f E F W B δ) :
    AmbientCech ρ f E F W δ where
  q := (fieldBoundary ρ f B (twisted E F W)).comp C.overlap.toLinearMap
  exactq := C.exact
  onto := by
    letI : (twisted E F W).IsQuasicoherent := twisted_qc E F W
    exact (fieldBoundary_onto ρ f B (twisted E F W)).comp C.overlap.surjective
  deeper D h := by
    letI : (twisted E F W).IsQuasicoherent := twisted_qc E F W
    let I := integralCycleIdeal E D
    let T := twisted E F W
    letI : (cycleTwist I T).IsQuasicoherent :=
      Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 T
    let m := cycleTwistι I T
    have hm : Function.Injective (sectionMap ρ f B.over m) :=
      inj_app (cycleTwistι I T) B.over
    obtain ⟨b,hb⟩ := cut_equiv (V.cut D) C.overlap (sectionMap ρ f B.over m) hm (C.image D h)
    refine ⟨(fieldBoundary ρ f B (cycleTwist I T)).comp b.toLinearMap,
      (fieldBoundary_onto ρ f B (cycleTwist I T)).comp b.surjective,?_⟩
    intro x
    change fieldMap ρ f 1 m (fieldBoundary ρ f B (cycleTwist I T) (b x)) =
      fieldBoundary ρ f B T (C.overlap x)
    rw [fieldBoundary_natural,hb]

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.fieldBoundary_natural
#print axioms QHD.StacksBridge.OpenCech.SectionModel.exact
#print axioms QHD.StacksBridge.OpenCech.SectionModel.ambient
