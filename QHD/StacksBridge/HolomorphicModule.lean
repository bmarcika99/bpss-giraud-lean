import QHD.StacksBridge.HolomorphicDifferential
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Module.Pi

/-! # The holomorphic scalar action

The de Rham differential is linear over the constants. Its individual
terms are modules over the ring of holomorphic functions.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter TopologicalSpace IsManifold
open scoped Topology ContDiff Manifold

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : FormLaw E)
  {U D : Opens V} {i : V}

theorem readForm_scale (g : U → ℂ) (a : U → E) (i : V) :
    readForm R (fun x => g x • a x) i =
      fun z => readForm functionLaw g i z • readForm R a i z := by
  funext z
  by_cases h : (surfaceChart i).symm z ∈ U
  · simp only [readForm, dif_pos h, map_smul] <;> rfl
  · simp only [readForm, dif_neg h, smul_zero]

theorem scaleForm_mem {g : U → ℂ} {a : U → E}
    (hg : g ∈ formModule functionLaw U) (ha : a ∈ formModule R U) :
    (fun x => g x • a x) ∈ formModule R U := by
  intro i x hx hi
  rw [readForm_scale]
  exact (hg i x hx hi).smul (ha i x hx hi)

def holoRing (U : Opens V) : Subalgebra ℂ (U → ℂ) :=
  (formModule functionLaw U).toSubalgebra (holoConstant U 1).property
    (fun _ _ hg ha => scaleForm_mem functionLaw hg ha)

def formsOver (U : Opens V) : Submodule (↥(holoRing U)) (U → E) where
  carrier := {a | a ∈ formModule R U}
  zero_mem' := (formModule R U).zero_mem
  add_mem' := (formModule R U).add_mem
  smul_mem' g _ ha := scaleForm_mem R (g := g.val) g.property ha

def restrictHolo (h : D ≤ U) : holoRing U →+* holoRing D where
  toFun g := restrictForm functionLaw h g
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem restrictForm_scale (h : D ≤ U) (g : holoRing U) (a : formsOver R U) :
    restrictForm R h (show formsOver R U from g • a) =
      (show formsOver R D from restrictHolo h g • (show formsOver R D from restrictForm R h a)) :=
  rfl

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

/-- A fixed linear functional on the coefficients in one chart. -/
def chartCoefficient (h : ∀ x ∈ U, x ∈ (surfaceChart i).source) (e : E →L[ℂ] ℂ) :
    formsOver R U →ₗ[↥(holoRing U)] holoRing U where
  toFun a := fromChart functionLaw i U (fun z => e (readForm R a.val i z)) h
    (fun x hx => e.contDiff.contDiffAt.comp _ (a.property i x hx (h x hx)))
  map_add' a b := by
    apply Subtype.ext
    funext x
    change e (readForm R (a.val + b.val) i (surfaceChart i x.val)) =
      e (readForm R a.val i (surfaceChart i x.val)) +
        e (readForm R b.val i (surfaceChart i x.val))
    rw [readForm_add, Pi.add_apply, map_add]
  map_smul' g a := by
    apply Subtype.ext
    funext x
    change e (readForm R (fun y => g.val y • a.val y) i (surfaceChart i x.val)) =
      g.val x • e (readForm R a.val i (surfaceChart i x.val))
    rw [readForm_scale, map_smul,
      readForm_at functionLaw g.val (h x.val x.property) x.property] <;> rfl

theorem chartCoefficient_apply (h : ∀ x ∈ U, x ∈ (surfaceChart i).source) (e : E →L[ℂ] ℂ)
    (a : formsOver R U) (x : U) :
    (chartCoefficient R h e a).val x = e (readForm R a.val i (surfaceChart i x.val)) :=
  rfl

theorem chartCoefficient_restrict (h : ∀ x ∈ U, x ∈ (surfaceChart i).source)
    (e : E →L[ℂ] ℂ) (a : formsOver R U) (k : D ≤ U) :
    chartCoefficient R (U := D) (i := i) (fun x hx => h x (k hx)) e (restrictForm R k a) =
      restrictHolo k (chartCoefficient R h e a) := by
  apply Subtype.ext
  funext x
  change e (readForm R (restrictForm R k a).val i (surfaceChart i x.val)) =
    e (readForm R a.val i (surfaceChart i x.val))
  rw [readForm_at R _ (h x.val (k x.property)) x.property,
    readForm_at R a.val (h x.val (k x.property)) (k x.property)] <;> rfl

end QHD.StacksBridge.HodgeComparison
