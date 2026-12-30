import QHD.Log.AffineNormal
import Mathlib.RingTheory.Kaehler.Basic

/-! # A finite family of functions and dual ordinary vector fields

A finite projective module of differentials admits a splitting using
exact differentials as generators. The resulting identity holds for
derivations with values in any module, in particular the function field.
-/

noncomputable section

namespace QHD.Log

set_option maxHeartbeats 800000

universe u v
variable {K R T : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup T] [Module R T]

/-- The differentials need only generate. Redundant columns are allowed. -/
structure CotangentSplitting (δ : T →ₗ[R] Derivation K R R) where
  size : ℕ
  z : Fin size → R
  v : Fin size → T
  identity : ∀ a : R, (∑ k, δ (v k) a • KaehlerDifferential.D K R (z k)) =
    KaehlerDifferential.D K R a

namespace CotangentSplitting

private theorem finite_differentials (K R : Type u) [Field K] [CommRing R] [Algebra K R]
    [Module.Finite R (KaehlerDifferential K R)] :
    ∃ (n : ℕ) (z : Fin n → R),
      Submodule.span R (Set.range fun k => KaehlerDifferential.D K R (z k)) = ⊤ := by
  let d := KaehlerDifferential.D K R
  have ht : Submodule.span R (Set.range d) = ⊤ :=
    KaehlerDifferential.span_range_derivation K R
  have fg : (Submodule.span R (Set.range d)).FG := by
    rw [ht]
    exact Module.Finite.fg_top
  obtain ⟨s,hs,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  obtain ⟨n,t,et⟩ := s.finite_toSet.fin_embedding
  have pre (i : Fin n) : ∃ a : R, d a = t i := by
    change t i ∈ Set.range d
    apply hs
    rw [← et]
    exact Set.mem_range_self i
  choose z hz using pre
  refine ⟨n,z,?_⟩
  have e : (fun k => d (z k)) = (fun k => t k) := funext hz
  change Submodule.span R (Set.range fun k => d (z k)) = ⊤
  rw [e,et,← eq,ht]

private def combination {n : ℕ} (a : Fin n → KaehlerDifferential K R) :
    (Fin n → R) →ₗ[R] KaehlerDifferential K R where
  toFun c := ∑ k, c k • a k
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
    RingHom.id_apply]

theorem exists_of_projective [Module.Finite R (KaehlerDifferential K R)]
    [Module.Projective R (KaehlerDifferential K R)]
    {δ : T →ₗ[R] Derivation K R R} (onto : Function.Surjective δ) :
    Nonempty (CotangentSplitting δ) := by
  obtain ⟨n,z,hz⟩ := finite_differentials K R
  let a := fun k => KaehlerDifferential.D K R (z k)
  have he : LinearMap.range (combination a) = ⊤ := by
    apply top_unique
    rw [← hz,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨fun k => if k = i then 1 else 0,?_⟩
    change (∑ k, (if k = i then (1 : R) else 0) • a k) = a i
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [if_neg hki,zero_smul]
    · simp
  obtain ⟨s,hs⟩ := (combination a).exists_rightInverse_of_surjective he
  let c := fun i : Fin n => (LinearMap.proj i : (Fin n → R) →ₗ[R] R).comp s
  choose v hv using fun i => onto ((c i).compDer (KaehlerDifferential.D K R))
  refine ⟨⟨n,z,v,?_⟩⟩
  intro b
  simp only [hv]
  exact LinearMap.congr_fun hs (KaehlerDifferential.D K R b)

variable {δ : T →ₗ[R] Derivation K R R} (s : CotangentSplitting δ)

theorem evaluate {V : Type v} [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower K R V] (D : Derivation K R V) (b : R) :
    (∑ k, δ (s.v k) b • D (s.z k)) = D b := by
  have e := congrArg D.liftKaehlerDifferential (s.identity b)
  simp only [map_sum,map_smul,Derivation.liftKaehlerDifferential_comp_D] at e
  exact e

theorem generic {H : Type v} [Field H] [Algebra K H] {j : R →+* H}
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (D : Derivation K H H) (b : R) :
    (∑ k, D (j (s.z k)) * j (δ (s.v k) b)) = D (j b) := by
  letI : Algebra R H := j.toAlgebra
  letI : IsScalarTower K R H := IsScalarTower.of_algebraMap_eq fun k => (base k).symm
  refine Eq.trans ?_ (s.evaluate (D.compAlgebraMap R) b)
  refine Finset.sum_congr rfl fun k _ => ?_
  change D (j (s.z k)) * j (δ (s.v k) b) = δ (s.v k) b • D (j (s.z k))
  rw [Algebra.smul_def,mul_comm] <;> rfl

end CotangentSplitting
end QHD.Log

#print axioms QHD.Log.CotangentSplitting.exists_of_projective
#print axioms QHD.Log.CotangentSplitting.evaluate
#print axioms QHD.Log.CotangentSplitting.generic
