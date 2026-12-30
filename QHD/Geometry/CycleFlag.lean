import QHD.Geometry.TerminalFiltration
import QHD.Geometry.CycleDimensions
import Mathlib.Algebra.Module.StablyFree.Basic

/-! # Quotients of sections by orders of vanishing

The ambient space already includes the initial twist W. The flag at D
consists of the sections that vanish to the additional order D.
All linear algebra here is over the coefficient field.
-/

noncomputable section

namespace QHD.Geometry
open QHD.Numerical

universe u v
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]

structure CycleFlag (ι : Type v) [Fintype ι] [DecidableEq ι] (K : Type u) [Field K] where
  space : ModuleCat.{u} K
  cut : ICycle ι → Submodule K space
  start : ∀ x, x ∈ cut 0
  nested : ∀ D i, 0 ≤ D → cut (bump D i) ≤ cut D

namespace CycleFlag
variable (U : CycleFlag ι K) (D : ICycle ι) (i : ι)

abbrev piece : ModuleCat.{u} K := ModuleCat.of K (U.space ⧸ U.cut D)

def project : U.space →ₗ[K] U.piece D := (U.cut D).mkQ

theorem onto : Function.Surjective (U.project D) := (U.cut D).mkQ_surjective

theorem kill (x : U.space) : U.project D x = 0 ↔ x ∈ U.cut D :=
  by rw [project,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

theorem initial : Subsingleton (U.piece 0) := by
  have h : ∀ x : U.piece 0, x = 0 := by
    intro x
    obtain ⟨y,rfl⟩ := U.onto 0 x
    exact (U.kill 0 y).2 (U.start y)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def shrink (h : 0 ≤ D) : U.piece (bump D i) →ₗ[K] U.piece D :=
  (U.cut (bump D i)).mapQ (U.cut D) LinearMap.id (U.nested D i h)

theorem shrink_project (h : 0 ≤ D) (x : U.space) :
    U.shrink D i h (U.project (bump D i) x) = U.project D x := rfl

/-- Only the restriction of read to cut D matters. -/
structure Layer (V : Type u) [AddCommGroup V] [Module K V] where
  read : U.space →ₗ[K] V
  onto : ∀ x, ∃ y ∈ U.cut D, read y = x
  detect : ∀ y ∈ U.cut D, y ∈ U.cut (bump D i) ↔ read y = 0

variable {U D i} {V : Type u} [AddCommGroup V] [Module K V]

theorem Layer.lifts (C : U.Layer D i V) :
    ∃ g : V →ₗ[K] U.space, (∀ x, g x ∈ U.cut D) ∧ ∀ x, C.read (g x) = x := by
  let f := C.read.comp (U.cut D).subtype
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y,hy,e⟩ := C.onto x
    exact ⟨⟨y,hy⟩,e⟩
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  exact ⟨(U.cut D).subtype.comp s, fun x => (s x).property,
    fun x => LinearMap.congr_fun hs x⟩

theorem Layer.extension (C : U.Layer D i V) (h : 0 ≤ D) :
    ∃ j : V →ₗ[K] U.piece (bump D i), ExactThree j (U.shrink D i h) ∧
      ∀ y ∈ U.cut D, j (C.read y) = U.project (bump D i) y := by
  obtain ⟨g,hg,eg⟩ := C.lifts
  let j := (U.project (bump D i)).comp g
  have hj : ∀ y ∈ U.cut D, j (C.read y) = U.project (bump D i) y := by
    intro y hy
    change U.project (bump D i) (g (C.read y)) = _
    rw [← sub_eq_zero,← map_sub,U.kill,C.detect _ ((U.cut D).sub_mem (hg _) hy),
      map_sub,eg,sub_self]
  refine ⟨j,⟨?_,?_,?_⟩,hj⟩
  · intro x y he
    have hz : j (x-y) = 0 := by rw [map_sub,he,sub_self]
    change U.project (bump D i) (g (x-y)) = 0 at hz
    rw [U.kill,C.detect _ (hg _),eg] at hz
    exact sub_eq_zero.mp hz
  · intro x
    obtain ⟨y,rfl⟩ := U.onto D x
    exact ⟨U.project (bump D i) y,rfl⟩
  · intro x
    constructor
    · obtain ⟨y,rfl⟩ := U.onto (bump D i) x
      rw [U.shrink_project,U.kill]
      exact fun hy => ⟨C.read y,hj _ hy⟩
    · rintro ⟨y,rfl⟩
      exact (U.kill D _).2 (hg y)

end CycleFlag

structure FlagMap (U V : CycleFlag ι K) where
  map : U.space →ₗ[K] V.space
  preserves : ∀ D, 0 ≤ D → ∀ x ∈ U.cut D, map x ∈ V.cut D

namespace FlagMap
variable {U V : CycleFlag ι K} (f : FlagMap U V) {D : ICycle ι}

def reduce (h : 0 ≤ D) : U.piece D →ₗ[K] V.piece D :=
  (U.cut D).mapQ (V.cut D) f.map (fun x hx => f.preserves D h x hx)

theorem reduce_project (h : 0 ≤ D) (x : U.space) :
    f.reduce h (U.project D x) = V.project D (f.map x) := rfl

theorem natural (h : 0 ≤ D) (i : ι) (x : U.piece (bump D i)) :
    V.shrink D i h (f.reduce (h.trans (le_bump D i)) x) =
      f.reduce h (U.shrink D i h x) := by
  obtain ⟨y,rfl⟩ := U.onto _ x
  rfl

end FlagMap
end QHD.Geometry

#print axioms QHD.Geometry.CycleFlag.Layer.extension
#print axioms QHD.Geometry.FlagMap.natural
