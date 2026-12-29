import QHD.StacksBridge.SheafCechFlags

/-! # The cut on actual sections is the single twist by W + D

The first computation is precisely the affine section formula of
Stacks IdealPowerMultipleComparison. The second keeps track of the
inclusion into the fixed untwisted module, using the product isomorphism
already constructed in CycleIdealProducts. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W D : ICycle ι}

/-- The sectionwise range, expressed over the native affine ring. -/
theorem affine_multiple [F.IsQuasicoherent] (I : X.IdealSheafData)
    (U : X.affineOpens) (x : Γ(F,U.val)) :
    (∃ y, (cycleTwistι I F).app U.val y = x) ↔
      x ∈ I.ideal U • (⊤ : Submodule Γ(X,U.val) Γ(F,U.val)) := by
  have h : (cycleSubmodule I F).toSubmodule.obj (op U.val) =
      I.ideal U ^ 1 • (⊤ : Submodule Γ(X,U.val) Γ(F,U.val)) :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.obj_idealPowerMultiple I 1 F U
  have he : x ∈ (cycleSubmodule I F).toSubmodule.obj (op U.val) ↔
      x ∈ I.ideal U ^ 1 • (⊤ : Submodule Γ(X,U.val) Γ(F,U.val)) :=
    Iff.of_eq (congrArg (fun N : Submodule Γ(X,U.val) Γ(F,U.val) => x ∈ N) h)
  rw [pow_one] at he
  refine Iff.trans ?_ he
  constructor
  · rintro ⟨y,rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

theorem iterated_image [F.IsQuasicoherent] (I J : X.IdealSheafData)
    (U : X.Opens) (x : Γ(cycleTwist J F,U)) :
    (∃ y, (cycleTwistι I (cycleTwist J F)).app U y = x) ↔
      ∃ z, (cycleTwistι (I * J) F).app U z = (cycleTwistι J F).app U x := by
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨(productTwistIso I J F).hom.app U y,?_⟩
    rw [← comp_apply,productTwistIso_hom_ι] <;> rfl
  · rintro ⟨z,hz⟩
    refine ⟨(productTwistIso I J F).inv.app U z,?_⟩
    apply inj_app (cycleTwistι J F) U
    change (cycleTwistι J F).app U ((cycleStepInclusion I J F).app U z) = _
    rw [← comp_apply,cycleStepInclusion_comp_ι]
    exact hz

abbrev twistFlag (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)
    (F : X.Modules) [F.IsCoherent] (W : ICycle ι) (U : X.Opens) : CycleFlag ι K :=
  letI : (twisted E F W).IsQuasicoherent := twisted_qc E F W
  sheafFlag ρ f E (twisted E F W) U

theorem cut_twist [F.IsCoherent] (hW : 0 ≤ W) (hD : 0 ≤ D)
    {U : X.Opens} (x : fieldSections ρ f (twisted E F W) U) :
    x ∈ (twistFlag ρ f E F W U).cut D ↔
      ∃ y, (cycleTwistι (integralCycleIdeal E (W+D)) F).app U y =
        (cycleTwistι (integralCycleIdeal E W) F).app U x := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  rw [ideal_add_effective E hW hD]
  exact iterated_image (integralCycleIdeal E D) (integralCycleIdeal E W) U x

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.affine_multiple
#print axioms QHD.StacksBridge.OpenCech.iterated_image
#print axioms QHD.StacksBridge.OpenCech.cut_twist
