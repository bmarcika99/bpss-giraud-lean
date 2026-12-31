import QHD.StacksBridge.AnalyticLineCoordinates

/-! # Smooth sections with values in the given line

A point value uses the generator chosen at that point. All regularity
conditions are imposed after changing to one fixed generator on an
open set. This lets us reuse the smooth sections of the surface.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
    {M : _root_.Modules (holoSpace V)} {A B D : Opens V}

namespace LineCover

variable (C : LineCover M) {i j : V}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]
  {R : SmoothLaw E} {S : SmoothLaw F}

theorem read_mul (R : SmoothLaw E) (g : B → ℂ) (a : B → E) (i : V) :
    readSmooth R (fun x => g x • a x) i =
      fun z => readForm functionLaw g i z • readSmooth R a i z := by
  funext z
  by_cases h : (surfaceChart i).symm z ∈ B
  · simp only [readSmooth,readForm,dif_pos h,map_smul] <;> rfl
  · simp only [readSmooth,readForm,dif_neg h,smul_zero]

def mulSmooth (g : holoRing B) (a : smoothModule R B) : smoothModule R B :=
  ⟨fun y => g.val y • a.val y, by
    intro i x hx hi
    rw [read_mul]
    exact ((g.property i x hx hi).restrict_scalars ℝ).smul (a.property i x hx hi)⟩

def localValue (i : V) (a : B → E) (y : ↥(B ⊓ C.dom i)) : E :=
  (C.changeOfFrame i y.val).val ⟨y.val,C.mem y.val,y.property.2⟩ • a ⟨y.val,y.property.1⟩

theorem localValue_self (a : B → E) (y : B) :
    C.localValue y.val a ⟨y.val,y.property,C.mem y.val⟩ = a y := by
  unfold localValue
  rw [C.change_self]
  exact one_smul ℂ _

theorem localValue_switch (a : B → E) {x : V} (hx : x ∈ B)
    (hi : x ∈ C.dom i) (hj : x ∈ C.dom j) :
    (C.changeOfFrame i j).val ⟨x,hj,hi⟩ • C.localValue j a ⟨x,hx,hj⟩ =
      C.localValue i a ⟨x,hx,hi⟩ := by
  unfold localValue
  rw [smul_smul,C.change_comp hi hj (C.mem x)]

def sections (R : SmoothLaw E) (B : Opens V) : Submodule (↥(holoRing B)) (B → E) where
  carrier := {a | ∀ i, C.localValue i a ∈ smoothModule R (B ⊓ C.dom i)}
  zero_mem' := by
    intro i
    have e : C.localValue i (0 : B → E) = 0 := funext fun _ => smul_zero _
    rw [e]
    exact Submodule.zero_mem _
  add_mem' := by
    intro a b ha hb i
    have e : C.localValue i (a+b) = C.localValue i a + C.localValue i b :=
      funext fun _ => smul_add _ _ _
    rw [e]
    exact Submodule.add_mem _ (ha i) (hb i)
  smul_mem' := by
    intro c a ha i
    let b : smoothModule R (B ⊓ C.dom i) := ⟨_,ha i⟩
    let g := restrictHolo (inf_le_left : B ⊓ C.dom i ≤ B) c
    have e : C.localValue i (c • a) = (mulSmooth g b).val :=
      funext fun y => smul_comm ((C.changeOfFrame i y.val).val ⟨y.val,C.mem y.val,y.property.2⟩)
        (g.val y) (a ⟨y.val,y.property.1⟩)
    rw [e]
    exact (mulSmooth g b).property

def readLine (i : V) (a : C.sections R B) : smoothModule R (B ⊓ C.dom i) :=
  ⟨_,a.property i⟩

def restrictLine (R : SmoothLaw E) (k : A ≤ B) :
    C.sections R B →ₛₗ[restrictHolo k] C.sections R A where
  toFun a := ⟨fun y => a.val ⟨y.val,k y.property⟩, fun i =>
    (restrictSmooth R (inf_le_inf k (le_refl (C.dom i))) (C.readLine i a)).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def onFrame (k : B ≤ C.dom i) (a : C.sections R B) : smoothModule R B :=
  restrictSmooth R (le_inf le_rfl k) (C.readLine i a)

def inFrame (k : B ≤ C.dom i) (a : smoothModule R B) : C.sections R B := by
  let t (y : B) := (C.changeOfFrame y.val i).val ⟨y.val,k y.property,C.mem y.val⟩ • a.val y
  refine ⟨t,?_⟩
  intro j
  let g := restrictHolo (inf_le_inf k (le_refl (C.dom j))) (C.changeOfFrame j i)
  let b := restrictSmooth R (inf_le_left : B ⊓ C.dom j ≤ B) a
  have e : C.localValue j t = (mulSmooth g b).val := by
    funext y
    unfold localValue t
    rw [smul_smul,C.change_comp y.property.2 (C.mem y.val) (k y.property.1)] <;> rfl
  rw [e]
  exact (mulSmooth g b).property

theorem on_inFrame (k : B ≤ C.dom i) (a : smoothModule R B) :
    C.onFrame k (C.inFrame k a) = a := by
  apply Subtype.ext
  funext y
  change (C.changeOfFrame i y.val).val ⟨y.val,C.mem y.val,k y.property⟩ •
    ((C.changeOfFrame y.val i).val ⟨y.val,k y.property,C.mem y.val⟩ • a.val y) = a.val y
  rw [smul_smul,C.change_comp (k y.property) (C.mem y.val) (k y.property),C.change_self]
  exact one_smul ℂ _

theorem in_onFrame (k : B ≤ C.dom i) (a : C.sections R B) :
    C.inFrame k (C.onFrame k a) = a := by
  apply Subtype.ext
  funext y
  exact (C.localValue_switch a.val y.property (C.mem y.val) (k y.property)).trans
    (C.localValue_self a.val y)

theorem onFrame_injective (R : SmoothLaw E) (k : B ≤ C.dom i) :
    Function.Injective (C.onFrame (R := R) k) :=
  Function.LeftInverse.injective (C.in_onFrame k)

theorem onFrame_zero (R : SmoothLaw E) (k : B ≤ C.dom i) :
    C.onFrame k (0 : C.sections R B) = 0 :=
  Subtype.ext (funext fun _ => smul_zero _)

theorem onFrame_res (l : A ≤ B) (k : A ≤ C.dom i) (a : C.sections R B) :
    C.onFrame k (C.restrictLine R l a) =
      restrictSmooth R (le_inf l k) (C.readLine i a) := rfl

theorem onFrame_change {j : V} (k : B ≤ C.dom i) (l : B ≤ C.dom j)
    (a : C.sections R B) :
    C.onFrame k a = mulSmooth (restrictHolo (le_inf l k) (C.changeOfFrame i j))
      (C.onFrame l a) :=
  Subtype.ext (funext fun y => (C.localValue_switch a.val y.property
    (k y.property) (l y.property)).symm)

end LineCover

end QHD.StacksBridge.Analytification
