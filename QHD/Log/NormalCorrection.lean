import QHD.Log.CotangentSplitting
import QHD.Log.PrimitiveFromSNC

/-! # Correcting an ordinary splitting along the divisor

Lift the normal coordinate vectors to wᵢ. Replace v by
v − ∑ᵢ v(xᵢ) wᵢ and adjoin the logarithmic columns xᵢ wᵢ.
Their dual coordinates are the original evaluations and dlog xᵢ.
The wᵢ are simultaneous lifts, even at a crossing.
-/

noncomputable section

universe u v w

namespace QHD.Log.AffineNormal

set_option maxHeartbeats 900000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K R T N : Type u} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]
    {H : Type w} [Field H] [Algebra K H] {j : R →+* H}
    {D : AffineNormal ι K R T N}

/-- The coordinates before taking the branch quotients. -/
def axisVector (i : ι) : ι → R := fun k => if k = i then 1 else 0

structure NormalLift (D : AffineNormal ι K R T N) where
  w : ι → T
  image : ∀ i, D.normal (w i) = D.quotient (axisVector i)

theorem normalLift_of_surjective (h : Function.Surjective D.normal) :
    Nonempty (NormalLift D) := by
  choose w hw using fun i => h (D.quotient (axisVector i))
  exact ⟨⟨w,hw⟩⟩

def value (D : AffineNormal ι K R T N) (b : R) : T →ₗ[R] R where
  toFun v := D.fields v b
  map_add' v w := by rw [map_add] <;> rfl
  map_smul' a v := by rw [map_smul] <;> rfl

namespace NormalLift
variable (l : NormalLift D)

def correct (v : T) : T := v - ∑ i, D.fields v (D.x i) • l.w i

theorem correct_log (v : T) : D.normal (l.correct v) = 0 := by
  have e : (∑ i, D.fields v (D.x i) • axisVector i) = D.jacobian v := by
    funext k
    rw [Finset.sum_apply]
    change (∑ i, D.fields v (D.x i) * (if k = i then 1 else 0)) = D.fields v (D.x k)
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ h
      rw [if_neg (Ne.symm h),mul_zero]
    · simp
  unfold correct
  rw [map_sub,map_sum]
  apply sub_eq_zero.mpr
  have he := congrArg D.quotient e
  rw [map_sum] at he
  simp only [map_smul,l.image] at he ⊢
  exact he.symm

theorem scaled_log (i : ι) : D.normal (D.x i • l.w i) = 0 := by
  rw [map_smul,l.image,← map_smul,D.zero]
  intro k
  change D.x k ∣ D.x i * (if k = i then 1 else 0)
  by_cases h : k = i
  · subst k
    simp
  · rw [if_neg h,mul_zero]
    exact dvd_zero _

theorem corrected_value (v : T) (b : R) :
    D.fields (l.correct v) b =
      D.fields v b - ∑ i, D.fields v (D.x i) * D.fields (l.w i) b := by
  change D.value b (l.correct v) = _
  unfold correct
  rw [map_sub,map_sum]
  simp only [map_smul,smul_eq_mul] <;> rfl

variable (s : CotangentSplitting D.fields)

/-- Keep the two kinds of column distinct until the final reindexing. -/
def column : Fin s.size ⊕ ι → T
  | .inl k => l.correct (s.v k)
  | .inr i => D.x i • l.w i

theorem column_log (t : Fin s.size ⊕ ι) : D.normal (l.column s t) = 0 := by
  cases t with
  | inl k => exact l.correct_log _
  | inr i => exact l.scaled_log i

def dual (P : Plane K H) (j : R →+* H) : Fin s.size ⊕ ι → ((H × H) →ₗ[H] H)
  | .inl k => P.atFunction (j (s.z k))
  | .inr i => logarithmicDual P (j (D.x i))

theorem correction_sum (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (δ : Derivation K H H) (b : R) :
    (∑ k, δ (j (s.z k)) * j (D.fields (l.correct (s.v k)) b)) =
      δ (j b) - ∑ i, δ (j (D.x i)) * j (D.fields (l.w i) b) := by
  simp only [l.corrected_value,map_sub,map_sum,map_mul,mul_sub,Finset.sum_sub_distrib,
    Finset.mul_sum,s.generic base δ b]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,s.generic base δ (D.x i)]

theorem expansion (P : Plane K H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k) (nz : ∀ i, j (D.x i) ≠ 0)
    (y : H × H) (b : R) :
    (∑ t, dual s P j t y * j (D.fields (l.column s t) b)) = P.action y (j b) := by
  have term (i : ι) :
      dual s P j (.inr i) y * j (D.fields (l.column s (.inr i)) b) =
        P.action y (j (D.x i)) * j (D.fields (l.w i) b) := by
    have h : D.fields (D.x i • l.w i) b = D.x i * D.fields (l.w i) b :=
      map_smul (D.value b) (D.x i) (l.w i)
    change ((j (D.x i))⁻¹ * P.atFunction (j (D.x i)) y) *
      j (D.fields (D.x i • l.w i) b) = _
    rw [Plane.atFunction_apply,h,map_mul]
    field_simp [nz i] <;> ring
  rw [Fintype.sum_sum_type]
  simp only [term]
  simp only [dual,column,Plane.atFunction_apply]
  rw [l.correction_sum s base,sub_add_cancel]

end NormalLift
end QHD.Log.AffineNormal

#print axioms QHD.Log.AffineNormal.normalLift_of_surjective
#print axioms QHD.Log.AffineNormal.NormalLift.correct_log
#print axioms QHD.Log.AffineNormal.NormalLift.scaled_log
#print axioms QHD.Log.AffineNormal.NormalLift.expansion
