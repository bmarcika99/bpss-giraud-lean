import QHD.StacksBridge.RegularSectionFrames
import QHD.StacksBridge.HolomorphicComparisonMap

/-! # Transport of a regular frame to the holomorphic module

Compare with a chart frame on the intersection of two Zariski opens.
The differentials defining the chart need only be regular on the second
open. Their expressions in the first frame give surjectivity there,
and equality of ranks gives uniqueness of the analytic coefficients.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directForms f R)
  {U W : Y.Opens} {D : Opens V} {n : ℕ}

abbrev analyticScalars {U : Y.Opens} {D : Opens V} (k : D ≤ holoOpen f U) :
    Γ(Y,U) →+* holoRing D :=
  (restrictHolo k).comp (holomorphicValue f U)

def restrictedImage (k : D ≤ holoOpen f U) :
    Γ(F,U) →ₛₗ[analyticScalars f k] ↥(formsOver R D) where
  toFun s := restrictForm R k (φ.val.app (op U) s)
  map_add' s t := by
    have e : (show formsOver R (holoOpen f U) from φ.val.app (op U) (s + t)) =
        (show formsOver R (holoOpen f U) from φ.val.app (op U) s) +
        (show formsOver R (holoOpen f U) from φ.val.app (op U) t) :=
      (φ.val.app (op U)).hom.map_add s t
    exact congrArg (restrictForm R k) e
  map_smul' a s := by
    have e : (show formsOver R (holoOpen f U) from φ.val.app (op U) (a • s)) =
        holomorphicValue f U a • (show formsOver R (holoOpen f U) from φ.val.app (op U) s) :=
      (φ.val.app (op U)).hom.map_smul a s
    exact congrArg (restrictForm R k) e

theorem restrictedImage_res (j : W ≤ U) (k : D ≤ holoOpen f W)
    (l : D ≤ holoOpen f U) (s : Γ(F,U)) :
    restrictedImage f φ k (regularRes F j s) = restrictedImage f φ l s := by
  let i : holoOpen f W ≤ holoOpen f U := fun _ hx => j hx
  have e : (show formsOver R (holoOpen f W) from φ.val.app (op W) (regularRes F j s)) =
      (show formsOver R (holoOpen f W) from restrictForm R i (φ.val.app (op U) s)) :=
    PresheafOfModules.naturality_apply φ.val (homOfLE j).op s
  exact congrArg (restrictForm R k) e

/-- Only the image of the specified morphism can supply the frame. -/
def HasComparisonFrames (n : ℕ) : Prop :=
  ∀ x : V, ∃ (W : Y.Opens) (t : Fin n → Γ(F,W)) (B : Opens V), x ∈ B ∧
    ∃ l : B ≤ holoOpen f W, ∀ (D : Opens V) (j : D ≤ B),
      Function.Bijective (frameMap ↥(holoRing D)
        (fun i => restrictedImage f φ (j.trans l) (t i)))

theorem analyticFrame_transfer (k : D ≤ holoOpen f U) (l : D ≤ holoOpen f W)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s) (t : Fin n → Γ(F,W))
    (ht : Function.Bijective (frameMap ↥(holoRing D) (fun i => restrictedImage f φ l (t i)))) :
    Function.Bijective (frameMap ↥(holoRing D) (fun i => restrictedImage f φ k (s i))) := by
  apply frameMap_bijective_of_range _ _ _ ht
  intro i
  let Z := U ⊓ W
  have a : Z ≤ U := inf_le_left
  have b : Z ≤ W := inf_le_right
  have m : D ≤ holoOpen f Z := fun _ hx => ⟨k hx, l hx⟩
  let u (j : Fin n) : Γ(F,Z) := regularRes F a (s j)
  obtain ⟨c, hc⟩ := (hs Z a).2 (regularRes F b (t i))
  have e : (fun j => restrictedImage f φ m (u j)) =
      fun j => restrictedImage f φ k (s j) :=
    funext fun j => restrictedImage_res f φ a m k (s j)
  refine LinearMap.mem_range.mpr ⟨fun j => analyticScalars f m (c j), ?_⟩
  have eq := image_frameMap (A := Γ(Y,Z)) (B := ↥(holoRing D))
    (M := Γ(F,Z)) (N := ↥(formsOver R D)) (ρ := analyticScalars f m)
    (restrictedImage f φ m) u c
  change frameMap Γ(Y,Z) u c = regularRes F b (t i) at hc
  rw [hc, restrictedImage_res f φ b m l, e] at eq
  exact eq.symm

theorem analyticFrame_near (h : HasComparisonFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s)
    (x : V) (hx : x ∈ holoOpen f U) :
    ∃ D : Opens V, x ∈ D ∧ ∃ k : D ≤ holoOpen f U,
      ∀ (B : Opens V) (j : B ≤ D),
        Function.Bijective (frameMap ↥(holoRing B)
          (fun i => restrictedImage f φ (j.trans k) (s i))) := by
  obtain ⟨W, t, A, hxA, l, ht⟩ := h x
  refine ⟨A ⊓ holoOpen f U, ⟨hxA, hx⟩, inf_le_right, ?_⟩
  intro B j
  have i : B ≤ A := j.trans inf_le_left
  exact analyticFrame_transfer f φ (j.trans inf_le_right) (i.trans l) s hs t (ht B i)

end QHD.StacksBridge.Analytification
