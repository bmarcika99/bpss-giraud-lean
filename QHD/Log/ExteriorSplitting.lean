import QHD.Log.CotangentSplitting
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-! # The exterior square of a finite splitting of the differentials

We allow redundant exact differentials. The two indices are ordered,
so every minor occurs twice. Division by two takes place in the base
field, before passing to the coordinate ring.
-/

noncomputable section

universe u v w

namespace QHD.Log.Volume

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]

abbrev TwoForms (K R : Type u) [Field K] [CommRing R] [Algebra K R] :=
  ⋀[R]^2 (KaehlerDifferential K R)

abbrev Bivectors (K R : Type u) [Field K] [CommRing R] [Algebra K R] :=
  Module.Dual R (TwoForms K R)

abbrev Splitting (K R : Type u) [Field K] [CommRing R] [Algebra K R] :=
  CotangentSplitting (LinearMap.id : Derivation K R R →ₗ[R] Derivation K R R)

theorem exists_splitting [Module.Finite R (KaehlerDifferential K R)]
    [Module.Projective R (KaehlerDifferential K R)] : Nonempty (Splitting K R) := by
  change Nonempty (CotangentSplitting
    (LinearMap.id : Derivation K R R →ₗ[R] Derivation K R R))
  exact CotangentSplitting.exists_of_projective
    (δ := (LinearMap.id : Derivation K R R →ₗ[R] Derivation K R R))
    (fun x => ⟨x,rfl⟩)

def wedge (x y : KaehlerDifferential K R) : TwoForms K R :=
  exteriorPower.ιMulti R 2 ![x,y]

def differentials (K : Type u) [Field K] [Algebra K R] (a b : R) : TwoForms K R :=
  wedge (KaehlerDifferential.D K R a) (KaehlerDifferential.D K R b)

theorem wedge_swap (y x : KaehlerDifferential K R) : wedge y x = -wedge x y := by
  have e : (![x,y] : Fin 2 → KaehlerDifferential K R) ∘ Equiv.swap 0 1 = ![y,x] := by
    funext i
    fin_cases i <;> simp
  unfold wedge
  rw [← e]
  apply eq_neg_of_add_eq_zero_left
  exact (exteriorPower.ιMulti R 2 (M := KaehlerDifferential K R)).map_swap_add
    (![x,y] : Fin 2 → KaehlerDifferential K R) (by decide : (0 : Fin 2) ≠ 1)

private def wedgeRight (x : KaehlerDifferential K R) :
    KaehlerDifferential K R →ₗ[R] TwoForms K R :=
  (exteriorPower.ιMulti R 2).toMultilinearMap.toLinearMap ![x,0] 1

private theorem wedgeRight_apply (x y : KaehlerDifferential K R) :
    wedgeRight x y = wedge x y := by
  have e : Function.update (![x,0] : Fin 2 → KaehlerDifferential K R) 1 y = ![x,y] := by
    funext i
    fin_cases i <;> simp
  change exteriorPower.ιMulti R 2 (Function.update ![x,0] 1 y) = _
  rw [e] <;> rfl

private theorem sum_at {I : Type*} {M N : Type*} [Fintype I] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : I → M →ₗ[R] N) (y : M) :
    (∑ i, f i) y = ∑ i, f i y := by
  let ev : (M →ₗ[R] N) →ₗ[R] N :=
    { toFun := fun g => g y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum ev f Finset.univ

variable (s : Splitting K R)

def functional (i : Fin s.size) : Module.Dual R (KaehlerDifferential K R) :=
  (s.v i).liftKaehlerDifferential

def generator (i : Fin s.size) : KaehlerDifferential K R :=
  KaehlerDifferential.D K R (s.z i)

theorem split_form (x : KaehlerDifferential K R) :
    (∑ i, functional s i x • generator s i) = x := by
  let f : KaehlerDifferential K R →ₗ[R] KaehlerDifferential K R :=
    ∑ i, (functional s i).smulRight (generator s i)
  have he (y : KaehlerDifferential K R) :
      f y = ∑ i, functional s i y • generator s i := by
    simp only [f,sum_at,LinearMap.smulRight_apply]
  have ef : f = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro b
    change f (KaehlerDifferential.D K R b) = KaehlerDifferential.D K R b
    rw [he]
    simp only [functional,Derivation.liftKaehlerDifferential_comp_D]
    exact s.identity b
  rw [← he,ef] <;> rfl

private theorem split_right (p : Bivectors K R) (x y : KaehlerDifferential K R) :
    (∑ i, functional s i y * p (wedge x (generator s i))) = p (wedge x y) := by
  let f := p.comp (wedgeRight x)
  have e := congrArg f (split_form s y)
  simp only [map_sum,map_smul,smul_eq_mul] at e
  simpa only [f,LinearMap.comp_apply,wedgeRight_apply] using e

theorem split_pair (p : Bivectors K R) (x y : KaehlerDifferential K R) :
    (∑ i, ∑ k, functional s i x *
      (functional s k y * p (wedge (generator s i) (generator s k)))) = p (wedge x y) := by
  simp only [← Finset.mul_sum,split_right]
  rw [wedge_swap x y,map_neg,← split_right s p y x,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [wedge_swap y,map_neg,mul_neg,neg_neg]

/-- The factor 1/2 is accounted for by interchanging the two indices. -/
theorem sum_minors {A : Type*} {I : Type*} [CommRing A] [Fintype I] (h : A) (hh : h + h = 1)
    (f : I → I → A) (skew : ∀ i k, f k i = -f i k) (a b : I → A) :
    (∑ t : I × I, h * f t.1 t.2 * (a t.1 * b t.2 - a t.2 * b t.1)) =
      ∑ i, ∑ k, a i * (b k * f i k) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_sub,Finset.sum_sub_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [skew i k]
  linear_combination a i * b k * f i k * hh

def minor (t : Fin s.size × Fin s.size) : Bivectors K R :=
  exteriorPower.alternatingMapToDual R (KaehlerDifferential K R) 2
    ![functional s t.1,functional s t.2]

theorem minor_wedge (t : Fin s.size × Fin s.size) (x y : KaehlerDifferential K R) :
    minor s t (wedge x y) = functional s t.1 x * functional s t.2 y -
      functional s t.2 x * functional s t.1 y := by
  unfold minor wedge
  rw [exteriorPower.alternatingMapToDual_apply_ιMulti,Matrix.det_fin_two] <;> rfl

theorem minor_differentials (t : Fin s.size × Fin s.size) (a b : R) :
    minor s t (differentials K a b) = s.v t.1 a * s.v t.2 b - s.v t.2 a * s.v t.1 b := by
  simp only [differentials,minor_wedge,functional,Derivation.liftKaehlerDifferential_comp_D]

theorem reconstruction (h : R) (hh : h + h = 1) (p : Bivectors K R) :
    (∑ t : Fin s.size × Fin s.size, (h * p (differentials K (s.z t.1) (s.z t.2))) • minor s t) = p := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  let x := v 0
  let y := v 1
  let f := fun i k => p (wedge (generator s i) (generator s k))
  have skew (i k) : f k i = -f i k := by unfold f; rw [wedge_swap,map_neg]
  change (∑ t : Fin s.size × Fin s.size, (h * f t.1 t.2) • minor s t) (exteriorPower.ιMulti R 2 v) =
    p (exteriorPower.ιMulti R 2 v)
  have hw : exteriorPower.ιMulti R 2 v = wedge x y := congrArg (exteriorPower.ιMulti R 2) hv
  rw [hw]
  simp only [sum_at,LinearMap.smul_apply,smul_eq_mul,minor_wedge]
  exact (sum_minors h hh f skew (fun i => functional s i x)
    (fun i => functional s i y)).trans (split_pair s p x y)

end QHD.Log.Volume
