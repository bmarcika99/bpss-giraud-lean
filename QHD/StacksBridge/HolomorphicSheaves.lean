import QHD.StacksBridge.HolomorphicLocalExact
import QHD.StacksBridge.CochainStalks

/-! # The sheaves of holomorphic forms over the constant complex sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace Opposite
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open scoped Manifold ContDiff

variable (V : TopCat.{0}) [ChartedSpace CPlane V]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def formPresheaf (R : FormLaw E) : (Opens V)ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj U := ModuleCat.of ℂ (formModule R U.unop)
  map f := ModuleCat.ofHom (restrictForm R f.unop.le)
  map_id _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl
  map_comp _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rfl

abbrev rawForms (R : FormLaw E) : rawModules V ℂ :=
  Stacks.ConstantSheaf.ofConstantRingPresheaf (formPresheaf V R)

abbrev holomorphicForms (R : FormLaw E) : bettiModules V ℂ :=
  (sheafifyC V ℂ).obj (rawForms V R)

def rawHolomorphicAug : rawUnit V ℂ ⟶ rawForms V functionLaw where
  app U := (ModuleCat.ofHom (holoConstant U.unop) :
    ModuleCat.of ℂ ℂ ⟶ ModuleCat.of ℂ (formModule functionLaw U.unop))
  naturality {U D} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]
variable {R : FormLaw E} {S : FormLaw F}

def rawFormD (d : FormOperator R S) : rawForms V R ⟶ rawForms V S where
  app U := ModuleCat.ofHom (formDifferential d U.unop)
  naturality {U D} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact differential_restrict d f.unop.le a

theorem rawHolomorphicAug_d : rawHolomorphicAug V ≫ rawFormD V gradientOp = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact gradient_constant U.unop c

theorem rawFormD_sq : rawFormD V gradientOp ≫ rawFormD V curlOp = 0 := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact holo_d_squared (U := U.unop) a

abbrev holomorphicD (d : FormOperator R S) :
    holomorphicForms V R ⟶ holomorphicForms V S :=
  (sheafifyC V ℂ).map (rawFormD V d)

theorem holomorphicD_sq : holomorphicD V gradientOp ≫ holomorphicD V curlOp = 0 := by
  unfold holomorphicD
  rw [← Functor.map_comp, rawFormD_sq, Functor.map_zero]

variable {V} (x : V)

theorem holo_constants_injective :
    Function.Injective (cochainStalkMap x (rawHolomorphicAug V)) := by
  apply cochainStalk_injective
  intro U hx a b h
  exact congrArg (fun s : formModule functionLaw U => s.val ⟨x, hx⟩) h

theorem holo_constants_exact (a : cochainStalk x (rawForms V functionLaw))
    (ha : cochainStalkMap x (rawFormD V gradientOp) a = 0) :
    ∃ c : cochainStalk x (rawUnit V ℂ), cochainStalkMap x (rawHolomorphicAug V) c = a := by
  refine cochainStalk_lift x (rawHolomorphicAug V) (rawFormD V gradientOp) ?_ a ha
  intro U hx s hs
  obtain ⟨D, h, hd, c, hc⟩ := holo_locally_constant hx s hs
  exact ⟨D, homOfLE h, hd, c, hc⟩

theorem holo_one_exact (a : cochainStalk x (rawForms V covectorLaw))
    (ha : cochainStalkMap x (rawFormD V curlOp) a = 0) :
    ∃ b : cochainStalk x (rawForms V functionLaw),
      cochainStalkMap x (rawFormD V gradientOp) b = a := by
  refine cochainStalk_lift x (rawFormD V gradientOp) (rawFormD V curlOp) ?_ a ha
  intro U hx s hs
  obtain ⟨D, h, hd, b, hb⟩ := holo_locally_exact_one hx s hs
  exact ⟨D, homOfLE h, hd, b, hb⟩

theorem holo_two_exact (a : cochainStalk x (rawForms V volumeLaw)) :
    ∃ b : cochainStalk x (rawForms V covectorLaw),
      cochainStalkMap x (rawFormD V curlOp) b = a := by
  let g : rawForms V volumeLaw ⟶ rawForms V volumeLaw := 0
  have ha : cochainStalkMap x g a = 0 := by
    unfold cochainStalkMap g
    rw [Functor.map_zero, Functor.map_zero] <;> rfl
  refine cochainStalk_lift x (rawFormD V curlOp) g ?_ a ha
  intro U hx s _
  obtain ⟨D, h, hd, b, hb⟩ := holo_locally_exact_two hx s
  exact ⟨D, homOfLE h, hd, b, hb⟩

end QHD.StacksBridge.HodgeComparison
