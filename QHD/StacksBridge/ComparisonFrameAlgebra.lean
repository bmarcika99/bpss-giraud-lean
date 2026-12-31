import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Comparing two frames over a ring

Surjectivity of a square change of coordinates suffices even over a
ring with zero divisors. We also identify the map on coordinates with
the extension of the original semilinear map to the tensor product.
-/

noncomputable section

open scoped TensorProduct

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false

variable (A : Type) [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {n : ℕ}

def frameMap (u : Fin n → M) : (Fin n → A) →ₗ[A] M where
  toFun c := ∑ i, c i • u i
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    change (∑ i, (a • c i) • u i) = a • (∑ i, c i • u i)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_assoc a (c i) (u i)

theorem frameMap_single (u : Fin n → M) (i : Fin n) :
    frameMap A u (Pi.single i 1) = u i := by
  change (∑ j, (Pi.single i (1 : A) : Fin n → A) j • u j) = u i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Pi.single_eq_of_ne h, zero_smul]
  · simp

theorem frameMap_one (u : Fin 1 → M) (h : Function.Bijective (fun a : A => a • u 0)) :
    Function.Bijective (frameMap A u) := by
  have e (c : Fin 1 → A) : frameMap A u c = c 0 • u 0 :=
    Fin.sum_univ_one (fun i => c i • u i)
  constructor
  · intro c d hcd
    rw [e, e] at hcd
    funext j
    fin_cases j
    exact h.1 hcd
  · intro x
    obtain ⟨a, ha⟩ := h.2 x
    exact ⟨fun _ => a, (e (fun _ => a)).trans ha⟩

theorem frameMap_two (u : Fin 2 → M)
    (h : Function.Bijective (fun c : A × A => c.1 • u 0 + c.2 • u 1)) :
    Function.Bijective (frameMap A u) := by
  have e (c : Fin 2 → A) : frameMap A u c = c 0 • u 0 + c 1 • u 1 :=
    Fin.sum_univ_two (fun i => c i • u i)
  constructor
  · intro c d hcd
    rw [e, e] at hcd
    have hc : (c 0, c 1) = (d 0, d 1) := by
      apply h.1
      exact hcd
    funext j
    fin_cases j
    · exact congrArg Prod.fst hc
    · exact congrArg Prod.snd hc
  · intro x
    obtain ⟨p, hp⟩ := h.2 x
    exact ⟨![p.1, p.2], (e ![p.1, p.2]).trans hp⟩

theorem frameMap_bijective_of_range (u v : Fin n → M)
    (hv : Function.Bijective (frameMap A v))
    (h : ∀ i, v i ∈ LinearMap.range (frameMap A u)) :
    Function.Bijective (frameMap A u) := by
  have onto : Function.Surjective (frameMap A u) := by
    intro m
    obtain ⟨c, rfl⟩ := hv.2 m
    apply LinearMap.mem_range.mp
    change (∑ i, c i • v i) ∈ LinearMap.range (frameMap A u)
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ (c i) (h i))
  letI : Module.Finite A M := Module.Finite.of_surjective (frameMap A v) hv.2
  exact OrzechProperty.bijective_of_surjective_of_injective (frameMap A v) (frameMap A u)
    hv.1 onto

variable {A} {B : Type} [CommRing B] {N : Type} [AddCommGroup N] [Module B N]
  {ρ : A →+* B}

theorem image_frameMap (g : M →ₛₗ[ρ] N) (u : Fin n → M) (c : Fin n → A) :
    g (frameMap A u c) = frameMap B (fun i => g (u i)) (fun i => ρ (c i)) := by
  change g (∑ i, c i • u i) = ∑ i, ρ (c i) • g (u i)
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => g.map_smulₛₗ (c i) (u i)

/-- The map defined by sending a simple tensor to the corresponding
multiple of the image section. -/
def extendSections (g : M →ₛₗ[ρ] N) :
    letI : Algebra A B := ρ.toAlgebra
    B ⊗[A] M →ₗ[B] N := by
  letI : Algebra A B := ρ.toAlgebra
  letI : Module A N := Module.compHom N ρ
  letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l : M →ₗ[A] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a m => g.map_smulₛₗ a m }
  exact l.liftBaseChange B

theorem extendSections_tmul (g : M →ₛₗ[ρ] N) (b : B) (m : M) :
    letI : Algebra A B := ρ.toAlgebra
    extendSections g (b ⊗ₜ[A] m) = b • g m :=
  rfl

theorem extendSections_bijective (g : M →ₛₗ[ρ] N) (u : Fin n → M)
    (hu : Function.Bijective (frameMap A u))
    (hv : Function.Bijective (frameMap B (fun i => g (u i)))) :
    letI : Algebra A B := ρ.toAlgebra
    Function.Bijective (extendSections g) := by
  letI : Algebra A B := ρ.toAlgebra
  let e := LinearEquiv.ofBijective (frameMap A u) hu
  let b := Module.Basis.ofEquivFun e.symm
  have hb (i : Fin n) : b i = u i := by
    have he := congrFun (Module.Basis.coe_ofEquivFun e.symm) i
    exact he.trans (frameMap_single A u i)
  let d := (b.baseChange B).equivFun.symm
  have hd (c : Fin n → B) :
      extendSections g (d c) = frameMap B (fun i => g (u i)) c := by
    rw [show d c = ∑ i, c i • (b.baseChange B) i from
      (b.baseChange B).equivFun_symm_apply c, map_sum]
    change _ = ∑ i, c i • g (u i)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Module.Basis.baseChange_apply, hb, extendSections_tmul, one_smul]
  constructor
  · intro x y he
    obtain ⟨c, rfl⟩ := d.surjective x
    obtain ⟨a, rfl⟩ := d.surjective y
    rw [hd, hd] at he
    exact congrArg d (hv.1 he)
  · intro y
    obtain ⟨c, hc⟩ := hv.2 y
    exact ⟨d c, (hd c).trans hc⟩

end QHD.StacksBridge.Analytification
