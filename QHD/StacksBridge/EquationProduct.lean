import QHD.Log.AxisResidue
import QHD.StacksBridge.NodeOperator

/-! # The whole cycle equation on an affine chart

Every coefficient of a twisted field is divisible by the product of
the equations. At the generic point of a branch the normalized product
is a unit, including the factors from every other component.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}

namespace AffineRingData

variable (B : AffineRingData E atlas U)

theorem mem_of_order (t : Γ(X,U.val)) :
    t ∈ (E i).ideal U ↔ (atlas.branch i).chart.vanishes (B.j t) ∨ ¬ B.places.meets i := by
  classical
  constructor
  · intro ht
    by_cases h : B.places.meets i
    · left
      have e := (B.cartier i).vanishing t ht (.inl ⟨i,h⟩)
      let C := (atlas.branch i).chart
      change (C.x ^ basisCycle i i)⁻¹ * B.j t ∈ C.R at e
      rw [basisCycle_same,zpow_one] at e
      exact ⟨_,e,(mul_inv_cancel_left₀ C.hx _).symm⟩
    · exact Or.inr h
  · intro ht
    have test : ∀ p : B.places.Point, B.places.factor (basisCycle i) p * B.j t ∈
        (B.places.chart p).R := by
      intro p
      by_cases e : B.places.order (basisCycle i) p = 0
      · rw [Places.factor,e,zpow_zero,inv_one,one_mul]
        exact B.normal.regular t p
      rcases p with ⟨k,hk⟩|c
      · have he : k = i := by
          by_contra hn
          exact e (basisCycle_other hn)
        subst k
        obtain ⟨r,hr,er⟩ := ht.resolve_right (not_not.mpr hk)
        let C := (atlas.branch i).chart
        change (C.x ^ basisCycle i i)⁻¹ * B.j t ∈ C.R
        rw [basisCycle_same,zpow_one,er,inv_mul_cancel_left₀ C.hx]
        exact hr
      · exact (e rfl).elim
    obtain ⟨b,hb,h⟩ := (B.compute (basis_nonneg i) _).mpr test
    rw [ideal_basis,B.normal.injective h] at hb
    exact hb

theorem mem_iff_vanishes (hi : B.places.meets i) (t : Γ(X,U.val)) :
    t ∈ (E i).ideal U ↔ (atlas.branch i).chart.vanishes (B.j t) :=
  (B.mem_of_order t).trans (or_iff_left (not_not.mpr hi))

variable (x : ι → Γ(X,U.val)) (eq : ∀ k t, t ∈ (E k).ideal U ↔ x k ∣ t)

include eq in
private theorem factor_unit (p : B.places.Point) (k : ι) :
    ∃ r ∈ (B.places.chart p).R, (B.places.factor (basisCycle k) p * B.j (x k)) * r = 1 := by
  let c := B.cartier k
  let u := B.places.factor (basisCycle k) p
  have hn : u ≠ 0 := B.places.factor_ne _ _
  have h (t : Fin c.size) : ∃ b, c.gen t = x k * b := (eq k _).mp (c.mem t)
  choose b hb using h
  refine ⟨∑ t, B.j (b t) * (u⁻¹ * c.dual t),Subalgebra.sum_mem _ (fun t _ =>
    (B.places.chart p).R.mul_mem (B.normal.regular _ p) (c.poles t p)),?_⟩
  rw [Finset.mul_sum]
  refine Eq.trans ?_ c.unit
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hb,map_mul]
  change u * B.j (x k) * (B.j (b t) * (u⁻¹ * c.dual t)) = _
  field_simp
  <;> ring

theorem product_step {R : Type*} [CommRing R] (y : ι → R)
    (D : ICycle ι) (k : ι) (hD : 0 ≤ D) :
    equationProduct y (bump D k) = y k * equationProduct y D := by
  have e (b : ι) : y b ^ (bump D k b).toNat =
      (if b = k then y b else 1) * y b ^ (D b).toNat := by
    by_cases h : b = k
    · subst b
      have hd : 0 ≤ D k := hD k
      rw [if_pos rfl,bump_same,show (D k + 1).toNat = (D k).toNat + 1 by omega,pow_succ']
    · rw [if_neg h,bump_other _ h,one_mul]
  unfold equationProduct
  simp only [e,Finset.prod_mul_distrib]
  simp

include eq in
theorem generator (hi : B.places.meets i) (hW : 0 ≤ W) :
    (atlas.branch i).chart.Generator (W i) (B.j (equationProduct x W)) := by
  let p : B.places.Point := .inl ⟨i,hi⟩
  let C := (atlas.branch i).chart
  unfold Chart.Generator
  rw [Chart.top_formula (atlas.det i)]
  refine induction_by_bumps (fun D => ∃ r ∈ C.R,
    (B.places.factor D p * B.j (equationProduct x D)) * r = 1) ?_ ?_ W hW
  · exact ⟨1,C.R.one_mem,by simp [Places.factor_zero,equationProduct]⟩
  · intro D k hD ih
    obtain ⟨r,hr,er⟩ := ih
    obtain ⟨t,ht,et⟩ := B.factor_unit x eq p k
    refine ⟨t*r,C.R.mul_mem ht hr,?_⟩
    rw [Places.factor_step,product_step x D k hD,map_mul,
      mul_mul_mul_comm (B.places.factor (basisCycle k) p) (B.places.factor D p),
      mul_mul_mul_comm _ _ t r,et,er,mul_one]

end AffineRingData

theorem divide_product [S.IsCoherent] (E : ι → X.IdealSheafData) (U : X.affineOpens)
    (x : ι → Γ(X,U.val)) (eq : ∀ k t, t ∈ (E k).ideal U ↔ x k ∣ t)
    (W : ICycle ι) (z : Γ(twisted E S W,U.val)) :
    ∃ v : Γ(S,U.val), equationProduct x W • v =
      (cycleTwistι (integralCycleIdeal E W) S).app U.val z := by
  have power (k : ι) (n : ℕ) :
      ((E k) ^ n).ideal U ≤ Ideal.span {x k ^ n} := by
    rw [Scheme.IdealSheafData.ideal_pow,← Ideal.span_singleton_pow]
    exact pow_le_pow_left' (show (E k).ideal U ≤ Ideal.span {x k} from
      fun t ht => Ideal.mem_span_singleton.mpr ((eq k t).mp ht)) n
  have prod (F : Finset ι) :
      (∏ k ∈ F, E k ^ (W k).toNat).ideal U ≤ Ideal.span {∏ k ∈ F, x k ^ (W k).toNat} := by
    induction F using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.prod_empty]; simp
    | @insert k F hk ih =>
      rw [Finset.prod_insert hk,Finset.prod_insert hk,← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mono (power k _) ih
  letI : S.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent S
  have h := (affine_multiple (F := S) (integralCycleIdeal E W) U _).mp ⟨z,rfl⟩
  refine Submodule.smul_induction_on h ?_ ?_
  · intro a ha y _
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (prod Finset.univ ha)
    exact ⟨r • y,by rw [hr]; exact (mul_smul (equationProduct x W) r y).symm⟩
  · rintro a b ⟨v,hv⟩ ⟨w,hw⟩
    exact ⟨v+w,by rw [smul_add,hv,hw]⟩

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

theorem regular_field [S.IsCoherent] (v : Γ(S,U.val)) (p : B.ringData.places.Point) :
    (B.ringData.places.chart p).regular 0 (B.fields.matrix.eval v) := by
  obtain ⟨z,hz⟩ := at_zero_onto E S U v
  have h := (B.fields.range_iff (W := 0) le_rfl _).mp ⟨z,rfl⟩
  have e : B.fields.rep 0 z = B.fields.matrix.eval v := congrArg B.fields.matrix.eval hz
  rw [e] at h
  let C := B.ringData.places.chart p
  apply (Rows.fields_test C 0 _).mp
  intro b
  have hb := h p b
  rw [Places.factor_zero,one_mul] at hb
  rw [zpow_zero,inv_one,one_mul]
  exact hb

theorem action_regular [S.IsCoherent] (v : Γ(S,U.val)) (t : Γ(X,U.val)) :
    ∃ y, B.ringData.j y = P.action (B.fields.matrix.eval v) (B.ringData.j t) := by
  apply B.ringData.normal.scalar.descend
  intro p
  exact Chart.action_mem (B.ringData.places.top_one p) (B.regular_field v p)
    (B.ringData.normal.regular t p)

end FramedOpen
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AffineRingData.mem_iff_vanishes
#print axioms QHD.StacksBridge.OpenCech.AffineRingData.generator
#print axioms QHD.StacksBridge.OpenCech.divide_product
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.action_regular
