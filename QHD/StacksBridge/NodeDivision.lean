import QHD.StacksBridge.SNCFrames
import QHD.StacksBridge.AffineTwistSections

/-! Division of a twisted field before taking its logarithmic derivative.
Only the two equations through the crossing need to be removed. The
calculation is over the actual ring of sections on the affine open. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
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

namespace Forest

def nodeFactor (W : ICycle ι) (i j : ι) (x : ι → Γ(X,U.val)) : Γ(X,U.val) :=
  ∏ k, (if k = i ∨ k = j then x k else 1) ^ (W k).toNat

private theorem factor_bound (E : ι → X.IdealSheafData) (U : X.affineOpens)
    (W : ICycle ι) (i j : ι) (x : ι → Γ(X,U.val))
    (hi : ∀ r ∈ (E i).ideal U, x i ∣ r) (hj : ∀ r ∈ (E j).ideal U, x j ∣ r) :
    (integralCycleIdeal E W).ideal U ≤ Ideal.span {nodeFactor (U := U) W i j x} := by
  let d (k : ι) : Γ(X,U.val) := if k = i ∨ k = j then x k else 1
  have h (k : ι) : (E k).ideal U ≤ Ideal.span {d k} := by
    intro r hr
    rw [Ideal.mem_span_singleton]
    unfold d
    split
    · rename_i e
      rcases e with rfl | rfl
      · exact hi r hr
      · exact hj r hr
    · exact one_dvd _
  have power (k : ι) (n : ℕ) :
      ((E k) ^ n).ideal U ≤ Ideal.span {d k ^ n} := by
    rw [Scheme.IdealSheafData.ideal_pow,← Ideal.span_singleton_pow]
    exact pow_le_pow_left' (h k) n
  have product (s : Finset ι) :
      (∏ k ∈ s, (E k) ^ (W k).toNat).ideal U ≤ Ideal.span {∏ k ∈ s, d k ^ (W k).toNat} := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Finset.prod_empty]
      simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk,Finset.prod_insert hk,← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mono (power k _) ih
  exact product Finset.univ

private theorem divide_multiple {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]
    {I : Ideal R} {d : R} (h : I ≤ Ideal.span {d})
    (x : B) (hx : x ∈ I • (⊤ : Submodule R B)) : ∃ y : B, d • y = x := by
  let m : B →ₗ[R] B := d • LinearMap.id
  have le : I • (⊤ : Submodule R B) ≤ LinearMap.range m := by
    refine Submodule.smul_le.mpr fun r hr y _ => ?_
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp (h hr)
    exact ⟨c • y,(mul_smul d c y).symm⟩
  exact le hx

/-- Existence suffices. The comparisons below hold for any such lift. -/
theorem divide_node [S.IsCoherent] (E : ι → X.IdealSheafData) (U : X.affineOpens)
    (W : ICycle ι) (i j : ι) (x : ι → Γ(X,U.val))
    (hi : ∀ r ∈ (E i).ideal U, x i ∣ r) (hj : ∀ r ∈ (E j).ideal U, x j ∣ r)
    (z : Γ(twisted E S W,U.val)) :
    ∃ y : Γ(S,U.val), nodeFactor (U := U) W i j x • y =
      (cycleTwistι (integralCycleIdeal E W) S).app U.val z := by
  letI : S.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent S
  exact divide_multiple (factor_bound E U W i j x hi hj) _
    ((affine_multiple (F := S) (integralCycleIdeal E W) U _).mp ⟨z,rfl⟩)

end Forest
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Forest.divide_node
