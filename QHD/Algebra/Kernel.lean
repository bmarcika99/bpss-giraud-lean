import QHD.Algebra.ForestGauge

/-! Transfer invertibility from Q to a characteristic-zero field, and
apply the forest gauge. The proof uses the already verified rational row
surjectivity rather than relying on determinant/base-change APIs. -/

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K] [Algebra ℚ K]

def rowOver (M : Intersection ι) (x : ι → K) (i : ι) : K :=
  ∑ j, (M.entry i j : K) * x j

/-- The rational inverse supplies a left inverse after extending scalars. -/
theorem rowOver_kernel (M : Intersection ι) (x : ι → K)
    (hx : ∀ i, M.rowOver x i = 0) : ∀ p, x p = 0 := by
  classical
  intro p
  obtain ⟨v,hv⟩ := M.row_surjective (fun j => if j = p then 1 else 0)
  let a : ι → K := fun i => algebraMap ℚ K (v i)
  have hcoef : ∀ j, (∑ i, a i * (M.entry i j : K)) = if j = p then 1 else 0 := by
    intro j
    have hh := congrFun hv j
    change M.row v j = (if j = p then 1 else 0) at hh
    have hmap := congrArg (algebraMap ℚ K) hh
    rw [row, map_sum] at hmap
    simp only [map_mul, map_intCast] at hmap
    calc
      (∑ i, a i * (M.entry i j : K)) = ∑ i, (M.entry j i : K) * a i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [M.symm i j, mul_comm]
      _ = _ := by
        by_cases h : j = p <;> simpa [a,h] using hmap
  have hcalc : (∑ i, a i * M.rowOver x i) = x p := by
    unfold rowOver
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      (∑ j, ∑ i, a i * ((M.entry i j : K) * x j)) =
          ∑ j, (∑ i, a i * (M.entry i j : K)) * x j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = x p := by simp [hcoef, ite_mul]
  have hsum : (∑ i, a i * M.rowOver x i) = 0 := by simp [hx]
  exact hcalc.symm.trans hsum

/-- Edge-scaled matrix. Its diagonal is unchanged (lambda_ii = 1). -/
def twistedRow (M : Intersection ι) (lam : ι → ι → K) (x : ι → K) (i : ι) : K :=
  ∑ j, (M.entry i j : K) * lam i j * x j

/-- Diagonal gauge converts the twisted system into the original system.
This works even for non-simple intersection matrices. -/
theorem twisted_kernel_of_gauge (M : Intersection ι) (lam : ι → ι → K) (τ c : ι → K)
    (diag : ∀ i, lam i i = 1) (hc : ∀ i, c i ≠ 0)
    (gauge : ∀ i j, M.Adjacent i j → lam i j * c j = c i)
    (hτ : ∀ i, M.twistedRow lam τ i = 0) : ∀ i, τ i = 0 := by
  classical
  let σ : ι → K := fun i => τ i / c i
  have he : ∀ i, τ i = c i * σ i := by
    intro i
    dsimp [σ]
    field_simp [hc i] <;> ring
  have hrow : ∀ i, M.twistedRow lam τ i = c i * M.rowOver σ i := by
    intro i
    unfold twistedRow rowOver
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      rw [diag i, mul_one, he i]
      ring
    · by_cases hp : 0 < M.entry i j
      · have hg := gauge i j ⟨h,hp⟩
        rw [he j]
        calc
          (M.entry i j : K) * lam i j * (c j * σ j) =
              (M.entry i j : K) * (lam i j * c j) * σ j := by ring
          _ = c i * ((M.entry i j : K) * σ j) := by rw [hg]; ring
      · have hz : M.entry i j = 0 := le_antisymm (le_of_not_gt hp) (M.offdiag i j h)
        simp [hz]
  have hσ : ∀ i, M.rowOver σ i = 0 := by
    intro i
    have hh := hτ i
    rw [hrow i] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hc i)
  have hzero := M.rowOver_kernel σ hσ
  intro i
  rw [he i,hzero i,mul_zero]

/-- The linear-algebraic endpoint of the zero-residue section argument.
The underlying intersection matrix can be the principal matrix of the
interior-vertex forest. Its negative definiteness is an explicit part of
its Intersection structure. -/
theorem twisted_forest_kernel (M : Intersection ι) (lam : ι → ι → K) (τ : ι → K)
    (diag : ∀ i, lam i i = 1)
    (recip : ∀ i j, M.Adjacent i j → lam i j * lam j i = 1)
    (forest : QHD.Algebra.LeafPeelable M.Adjacent)
    (hτ : ∀ i, M.twistedRow lam τ i = 0) : ∀ i, τ i = 0 := by
  obtain ⟨c,hc,hg⟩ := QHD.Algebra.forest_gauge_all M.Adjacent lam
    (fun _ _ h => M.adjacent_symm h) (fun i h => h.1 rfl) recip forest
  exact M.twisted_kernel_of_gauge lam τ c diag hc hg hτ

end QHD.Numerical.Intersection

#print axioms QHD.Numerical.Intersection.rowOver_kernel
#print axioms QHD.Numerical.Intersection.twisted_forest_kernel
