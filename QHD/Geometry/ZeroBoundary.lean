import QHD.Geometry.LogSections

/-! The sign of the tangent degree and the support of the neighbors of
a degree-zero component follow from the numerical anticanonical cycle.
No classification of the components of the zero block is required. -/

namespace QHD.Geometry
open QHD.Numerical QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι} {z : RCycle ι}

theorem count_marks (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) (i : ι) :
    M.valency i = ((M.neighbors i).card : ℤ) := by
  classical
  calc
    M.valency i = ∑ j ∈ M.neighbors i, M.offWeight i j := by
      unfold valency
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      by_cases h : i = j
      · simp [offWeight,h]
      have h₀ : ¬ 0 < M.entry i j :=
        fun hp => hj ((M.mem_neighbors i j).mpr ⟨h,hp⟩)
      have := M.offdiag i j h
      rw [offWeight,if_neg h]
      omega
    _ = ∑ _j ∈ M.neighbors i, (1 : ℤ) :=
      Finset.sum_congr rfl fun j hj => simple i j ((M.mem_neighbors i j).mp hj)
    _ = _ := by simp

theorem marks_pos (hc : M.CutConnected) (nodes : TwoNodes M) (i : ι) :
    0 < (M.neighbors i).card := by
  obtain ⟨a,b,hab,_⟩ := nodes
  have hn : ({i} : Finset ι) ≠ Finset.univ := by
    intro he
    have h (x : ι) : x = i := by
      apply Finset.mem_singleton.mp
      rw [he]
      exact Finset.mem_univ x
    exact hab ((h a).trans (h b).symm)
  obtain ⟨u,hu,j,hj,h⟩ := hc {i} (Finset.singleton_nonempty i) hn
  have he := Finset.mem_singleton.mp hu
  subst u
  exact Finset.card_pos.mpr ⟨j,(M.mem_neighbors i j).mpr
    ⟨fun eq => hj (Finset.mem_singleton.mpr eq.symm),h⟩⟩

def zeroDifference (M : Intersection ι) (z : RCycle ι) : RCycle ι :=
  castCycle (beforeZeros M z) - logClass z

theorem zeroDifference_eq (M : Intersection ι) (z : RCycle ι) (i : ι) :
    zeroDifference M z i = residue (shifted M z) (cutoff (shifted M z)) i := by
  simp only [zeroDifference,castCycle_apply,Pi.sub_apply,beforeZeros,Pi.add_apply,
    Int.cast_add,residue,shifted]
  ring

theorem zeroDifference_nonneg (M : Intersection ι) (z : RCycle ι) (i : ι) :
    0 ≤ zeroDifference M z i := by
  rw [zeroDifference_eq]
  exact cutoff_residue_nonneg _ _

theorem in_zero_iff (M : Intersection ι) (z : RCycle ι) (i : ι) :
    0 < zeroBlock M z i ↔ zeroDifference M z i = 0 := by
  rw [zeroDifference_eq]
  by_cases h : residue (shifted M z) (cutoff (shifted M z)) i = 0 <;>
    simp [zeroBlock,afterZero,h]

theorem zeroDifference_row (hz : M.IsAnticanonical z) (i : ι) :
    M.row (zeroDifference M z) i =
      (M.irow (beforeZeros M z) i : ℚ) - (logDegree M i : ℚ) := by
  rw [zeroDifference,M.row_sub,M.row_cast,M.logClass_row hz]
  simp [logDegree]

theorem zero_degree_le (hz : M.IsAnticanonical z) {i : ι} (hi : 0 < zeroBlock M z i) :
    logDegree M i ≤ M.irow (beforeZeros M z) i := by
  have h := M.row_le_of_eq (x := 0) (y := zeroDifference M z)
    (zeroDifference_nonneg M z) ((in_zero_iff M z i).mp hi).symm
  rw [M.row_zero,zeroDifference_row hz,sub_nonneg] at h
  exact_mod_cast h

theorem all_neighbors_in_zero (hz : M.IsAnticanonical z) {i j : ι}
    (hi : i ∈ interiorVertices M z) (e : M.Adjacent i j) : 0 < zeroBlock M z j := by
  obtain ⟨hi,he⟩ := (Finset.mem_filter.mp hi).2
  rw [in_zero_iff] at hi ⊢
  by_contra hn
  have h := M.row_pos_at_zero (zeroDifference M z) (zeroDifference_nonneg M z) hi
    (lt_of_le_of_ne (zeroDifference_nonneg M z j) (Ne.symm hn)) e.2
  rw [zeroDifference_row hz,he,sub_self] at h
  exact (lt_irrefl _) h

end QHD.Geometry

#print axioms QHD.Geometry.count_marks
#print axioms QHD.Geometry.zero_degree_le
#print axioms QHD.Geometry.all_neighbors_in_zero
