import QHD.Numerical.Peeling
import QHD.Numerical.ResolutionWeights
import QHD.Geometry.ZeroBoundary
import QHD.Log.AffineAxis

/-! # Removing a pole of a rational tangent field on the exceptional divisor

The tangent coefficient on a marked line has degree at most B.Eᵢ + 2.
For an effective nonzero pole cycle B, some component in its support has
more marks than this bound. The normal coefficient needs a different
argument, since B.Eᵢ need not be negative on that component.
-/

noncomputable section

namespace QHD.StacksBridge.TangentLift

open QHD.Numerical QHD.Geometry QHD.Log

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι}

/-- Apply the positive-part lemma to B minus the reduced divisor.
The cut argument handles reduced B, including the whole divisor. -/
theorem negative_marked_degree (hc : M.CutConnected)
    (hd : ∀ i, M.entry i i ≤ -2) (hs : ∃ i, M.entry i i < -2)
    (B : ICycle ι) (hB : 0 ≤ B) (hne : B ≠ 0) :
    ∃ i, 0 < B i ∧ M.irow B i + 2 < M.valency i := by
  by_contra! h
  let E : RCycle ι := fun _ => 1
  have cmp (i : ι) (hi : 0 < B i) : M.row E i ≤ M.row (castCycle B) i := by
    rw [M.row_cast,show M.row E i = _ from M.row_one i]
    exact_mod_cast (show M.entry i i + M.valency i ≤ M.irow B i by
      have h₁ := h i hi
      have h₂ := hd i
      omega)
  have le : ∀ j, castCycle B j ≤ E j := by
    intro j
    by_contra! hj
    obtain ⟨i,hi,hr⟩ := M.exists_positive_negative_row (castCycle B - E)
      ⟨j,sub_pos.mpr hj⟩
    have hi' : 0 < B i := by
      change 0 < (B i : ℚ) - 1 at hi
      exact_mod_cast (show 0 < (B i : ℚ) by linarith)
    rw [M.row_sub] at hr
    exact (not_lt_of_ge (cmp i hi')) (sub_neg.mp hr)
  have one (i : ι) (hi : 0 < B i) : castCycle B i = E i := by
    apply le_antisymm (le i)
    change (1 : ℚ) ≤ (B i : ℚ)
    exact_mod_cast (show 1 ≤ B i by omega)
  let s := Finset.univ.filter fun i => 0 < B i
  have mem (i : ι) : i ∈ s ↔ 0 < B i := by simp [s]
  have ne : s.Nonempty := by
    by_contra hem
    apply hne
    funext j
    exact le_antisymm (le_of_not_gt fun hj => hem ⟨j,(mem j).mpr hj⟩) (hB j)
  have full : s = Finset.univ := by
    by_contra hn
    obtain ⟨i,hi,j,hj,e⟩ := hc s ne hn
    have hp := (mem i).mp hi
    have hz : B j = 0 := le_antisymm (le_of_not_gt (mt (mem j).mpr hj)) (hB j)
    have pos := M.row_pos_at_zero (E - castCycle B) (i := i) (j := j)
      (fun k => sub_nonneg.mpr (le k)) (sub_eq_zero.mpr (one i hp).symm)
      (by change 0 < (1 : ℚ) - (B j : ℚ); simp [hz]) e
    rw [M.row_sub] at pos
    exact (not_lt_of_ge (cmp i hp)) (sub_pos.mp pos)
  have allpos (i : ι) : 0 < B i := (mem i).mp (by rw [full]; exact Finset.mem_univ i)
  obtain ⟨i,hi⟩ := hs
  have he : castCycle B = E := funext fun j => one j (allpos j)
  have eq := M.row_cast B i
  rw [he,show M.row E i = _ from M.row_one i] at eq
  have eq' : M.entry i i + M.valency i = M.irow B i := by exact_mod_cast eq
  have := h i (allpos i)
  omega

/-- Descend from an arbitrary common pole bound, without a choice of ordering. -/
theorem remove_poles (hc : M.CutConnected)
    (hd : ∀ i, M.entry i i ≤ -2) (hs : ∃ i, M.entry i i < -2)
    (P : ICycle ι → Prop)
    (step : ∀ B i, 0 ≤ B → 0 < B i → M.irow B i + 2 < M.valency i →
      P B → P (B - basisCycle i))
    (B : ICycle ι) (hB : 0 ≤ B) (h : P B) : P 0 :=
  effective_cycle_induction (fun T i => M.irow T i + 2 < M.valency i)
    (fun T => P T → P 0) (negative_marked_degree hc hd hs) id
    (fun T i hT hi hg ih ht => ih (step T i hT hi hg ht)) B hB h

variable {K R T N : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]

/-- At each crossing, logarithmicity on the other branch gives a root.
The transverse minor makes the derivative of its equation nonzero. -/
theorem tangent_zero {D : AffineNormal ι K R T N}
    {L : ∀ i, AffineAxis K (D.x i)} (m : AxisMarks M D L)
    (snc : D.Transverse) (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (d : Derivation K R R) (log : ∀ j, D.x j ∣ d (D.x j)) (i : ι)
    {l : ℤ} (deg : AtInfinity l ((L i).proj (d (L i).z))) (lt : l < M.valency i) :
    (L i).proj (d (L i).z) = 0 := by
  rw [count_marks simple i] at lt
  have roots (j : ι) (hj : j ∈ M.neighbors i) :
      ((L i).proj (d (L i).z)).eval (m.mark i j) = 0 := by
    have e := (M.mem_neighbors i j).mp hj
    have hj0 : (L i).point (m.mark i j) (D.x j) = 0 := m.second i j e
    obtain ⟨a,ha⟩ := log j
    have hz : (L i).point (m.mark i j) (d (D.x j)) = 0 := by
      rw [ha,map_mul,hj0,zero_mul]
    rw [AffineAxis.point_apply,(L i).chain d (log i),Polynomial.eval_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right ((L i).simple snc e.1.symm hj0)
  have h := tangent_shape (m.distinct snc i) deg lt.le roots
  rw [deg.coeff_zero _ lt,map_zero,zero_mul] at h
  exact h

end QHD.StacksBridge.TangentLift
