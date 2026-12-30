import QHD.Geometry.ExactDimensions
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit

/-!
# Logarithmic fields on a two-pointed component

In the two standard affine charts the normal coordinates satisfy
v = z^d u and w z = 1. The entries (a,b) are coefficients of u∂ᵤ
and z∂_z. Differentiating the two transition equations gives the
overlap condition below. A gluing map for such pairs is the only
geometric input on a two-pointed component.
-/

noncomputable section

namespace QHD.Log
open Polynomial
open QHD.Geometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def CompatibleFields (d : ℕ) (a b c e : Polynomial K) : Prop :=
  ∀ z : K, z ≠ 0 →
    c.eval (z⁻¹) * z^d = z^d * a.eval z +
      (z * b.eval z) * (derivative (X ^ d : Polynomial K)).eval z ∧
    z * (z⁻¹ * e.eval (z⁻¹)) + (z * b.eval z) * z⁻¹ = 0

def ChainGlue (d : ℕ) (l r : V →ₗ[K] K × K) : Prop :=
  ∀ a b c e : Polynomial K, CompatibleFields d a b c e →
    ∃ x, l x = (a.eval 0,b.eval 0) ∧ r x = (c.eval 0,e.eval 0)

theorem euler_monomial (d : ℕ) (z : K) :
    z * (derivative (X ^ d : Polynomial K)).eval z = (d : K) * z^d := by
  cases d with
  | zero => simp
  | succ n =>
    change z * (derivative (X ^ (n + 1) : Polynomial K)).eval z =
      ((n+1 : ℕ) : K) * z^(n+1)
    rw [derivative_X_pow_succ,eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

theorem ChainGlue.extend {d : ℕ} {l r : V →ₗ[K] K × K}
    (h : ChainGlue d l r) (a b : K) :
    ∃ x, l x = (a,b) ∧ r x = (a + (d : K)*b,-b) := by
  have hc : CompatibleFields d (C a) (C b) (C (a + (d : K)*b)) (C (-b)) := by
    intro z hz
    simp only [eval_C]
    constructor
    · linear_combination -b * euler_monomial d z
    · field_simp
      <;> ring
  simpa only [eval_C] using h _ _ _ _ hc

theorem injective_of_full_range {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] (f : V →ₗ[K] W) (hs : Function.Surjective f)
    (hd : Module.finrank K V ≤ Module.finrank K W) : Function.Injective f := by
  have he := LinearMap.finrank_range_add_finrank_ker f
  rw [range_dim_of_surjective f hs] at he
  have hk : Module.finrank K (LinearMap.ker f) = 0 := by omega
  have hz : Subsingleton (LinearMap.ker f) := Module.finrank_zero_iff.mp hk
  intro x y h
  have hm : x-y ∈ LinearMap.ker f := LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])
  exact sub_eq_zero.mp (congrArg Subtype.val (hz.elim ⟨x-y,hm⟩ 0))

variable [FiniteDimensional K V]

theorem ChainGlue.identify {d : ℕ} {l r : V →ₗ[K] K × K}
    (h : ChainGlue d l r) (hd : Module.finrank K V ≤ 2) :
    Function.Injective l ∧
    ∀ x, r x = ((l x).1 + (d : K)*(l x).2,-(l x).2) := by
  have hs : Function.Surjective l := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx,_⟩ := h.extend a b
    exact ⟨x,hx⟩
  have hi := injective_of_full_range l hs (by simpa [Module.finrank_prod] using hd)
  refine ⟨hi,?_⟩
  intro x
  obtain ⟨y,hy,hz⟩ := h.extend (l x).1 (l x).2
  have he : y = x := hi hy
  exact he ▸ hz

theorem generated_by_normal {α : Type*} (p : α → Prop) (v : α → V →ₗ[K] K × K)
    (hd : Module.finrank K V ≤ 1) (u : V) (hu : ∀ j, p j → v j u = (1,0))
    {i : α} (hi : p i) (x : V) :
    x = (v i x).1 • u ∧ ∀ j, p j → v j x = ((v i x).1,0) := by
  let f := (LinearMap.fst K K K).comp (v i)
  have he (c : K) : f (c • u) = c := by
    change (v i (c • u)).1 = c
    rw [map_smul,hu i hi]
    simp
  have hin := injective_of_full_range f (fun c => ⟨_,he c⟩) (by simpa using hd)
  have hx : x = (v i x).1 • u := hin (he (v i x).1).symm
  refine ⟨hx,fun j hj => ?_⟩
  calc
    v j x = v j ((v i x).1 • u) := congrArg (v j) hx
    _ = _ := by rw [map_smul,hu j hj]; simp

end QHD.Log

#print axioms QHD.Log.ChainGlue.extend
#print axioms QHD.Log.ChainGlue.identify
#print axioms QHD.Log.generated_by_normal
