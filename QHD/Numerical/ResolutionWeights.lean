import QHD.Numerical.ZeroDivisor

/-! Numerical logarithmic canonical class and the lower bound [L] >= E'.
The degree is the sum of off-diagonal entries (ordinary valency for a
simple resolution tree). The proof works with arbitrary nonnegative
integral off-diagonal entries. No path or tree library is required. -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Intersection

def offWeight (M : Intersection ι) (i j : ι) : ℤ :=
  if i = j then 0 else M.entry i j

def valency (M : Intersection ι) (i : ι) : ℤ := ∑ j, M.offWeight i j

def Adjacent (M : Intersection ι) (i j : ι) : Prop :=
  i ≠ j ∧ 0 < M.entry i j

theorem adjacent_symm (M : Intersection ι) {i j : ι} (h : M.Adjacent i j) :
    M.Adjacent j i := ⟨Ne.symm h.1, by rw [M.symm j i]; exact h.2⟩

theorem offWeight_nonneg (M : Intersection ι) (i j : ι) : 0 ≤ M.offWeight i j := by
  by_cases h : i = j
  · simp [offWeight, h]
  · simpa [offWeight, h] using M.offdiag i j h

theorem offWeight_pos (M : Intersection ι) {i j : ι} (h : M.Adjacent i j) :
    0 < M.offWeight i j := by
  simpa [offWeight, h.1] using h.2

/-- A vertex with two distinct neighbors has valency at least two. -/
theorem valency_ge_two (M : Intersection ι) {i j l : ι}
    (hj : M.Adjacent i j) (hl : M.Adjacent i l) (hne : j ≠ l) :
    2 ≤ M.valency i := by
  have h₁ := M.offWeight_pos hj
  have h₂ := M.offWeight_pos hl
  have hsum : M.offWeight i j + M.offWeight i l ≤ M.valency i := by
    unfold valency
    calc
      M.offWeight i j + M.offWeight i l = ∑ a ∈ ({j,l} : Finset ι), M.offWeight i a := by
        simp [hne]
      _ ≤ ∑ a, M.offWeight i a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ _
        · intro a _ _
          exact M.offWeight_nonneg i a
  omega

theorem row_one (M : Intersection ι) (i : ι) :
    M.row (fun _ => (1 : ℚ)) i = (M.entry i i : ℚ) + (M.valency i : ℚ) := by
  classical
  unfold row valency
  push_cast
  simp only [mul_one]
  calc
    (∑ j, (M.entry i j : ℚ)) = ∑ j, ((if j = i then (M.entry i i : ℚ) else 0) + (M.offWeight i j : ℚ)) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [offWeight]
      · simp [offWeight, h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- The nonleaf reduced divisor. -/
def innerCycle (M : Intersection ι) : ICycle ι := fun i => if 2 ≤ M.valency i then 1 else 0

def logClass (z : RCycle ι) : RCycle ι := z - (fun _ => (1 : ℚ))

theorem logClass_row (M : Intersection ι) {z : RCycle ι}
    (hz : M.IsAnticanonical z) (i : ι) :
    M.row (logClass z) i = 2 - (M.valency i : ℚ) := by
  unfold logClass
  rw [M.row_sub, hz i, M.row_one]
  ring

/-- Nonnegativity of any feasible logarithmic cycle follows directly from
positive anticanonical coefficients and integrality. -/
theorem log_feasible_nonneg (M : Intersection ι) {z : RCycle ι} {w : ICycle ι}
    (hz : ∀ i, 0 < z i) (hw : M.Feasible (logClass z) w) : 0 ≤ w := by
  intro i
  have h := M.feasible_ge hw i
  change z i - 1 ≤ (w i : ℚ) at h
  have h' : (-1 : ℚ) < (w i : ℚ) := by linarith [hz i]
  have h'' : (-1 : ℤ) < w i := by exact_mod_cast h'
  change (0 : ℤ) ≤ w i
  omega

theorem log_feasible_row_bound (M : Intersection ι) {z : RCycle ι} {w : ICycle ι}
    (hz : M.IsAnticanonical z) (hw : M.Feasible (logClass z) w) (i : ι) :
    M.row (castCycle w) i ≤ 2 - (M.valency i : ℚ) := by
  have h := hw i
  rw [M.row_sub, M.logClass_row hz] at h
  linarith

/-- A zero coefficient at a nonleaf forces all adjacent coefficients to
vanish. A zero coefficient at a node is impossible. -/
theorem log_zero_neighbor (M : Intersection ι) {z : RCycle ι} {w : ICycle ι}
    (hz : M.IsAnticanonical z) (hpos : ∀ i, 0 < z i)
    (hw : M.Feasible (logClass z) w) {i j : ι}
    (hi : w i = 0) (hd : 2 ≤ M.valency i) (hij : M.Adjacent i j) : w j = 0 := by
  have hn := M.log_feasible_nonneg hpos hw
  by_contra he
  have hp : 0 < w j := lt_of_le_of_ne (hn j) (Ne.symm he)
  have hcast : ∀ a, 0 ≤ castCycle w a := by
    intro a
    change (0 : ℚ) ≤ (w a : ℚ)
    have ha : (0 : ℤ) ≤ w a := hn a
    exact_mod_cast ha
  have hpcast : 0 < castCycle w j := by
    change (0 : ℚ) < (w j : ℚ)
    exact_mod_cast hp
  have hrow := M.row_pos_at_zero (castCycle w) (i := i) (j := j)
    hcast (by simp [hi]) hpcast hij.2
  have hd' : (2 : ℚ) ≤ (M.valency i : ℚ) := by exact_mod_cast hd
  linarith [M.log_feasible_row_bound hz hw i]

theorem log_node_pos (M : Intersection ι) {z : RCycle ι} {w : ICycle ι}
    (hz : M.IsAnticanonical z) (hpos : ∀ i, 0 < z i)
    (hw : M.Feasible (logClass z) w) {i : ι} (hd : 3 ≤ M.valency i) : 0 < w i := by
  have hn := M.log_feasible_nonneg hpos hw
  by_contra h
  have he : w i = 0 := le_antisymm (le_of_not_gt h) (hn i)
  have hrow : 0 ≤ M.row (castCycle w) i := by
    unfold row
    apply Finset.sum_nonneg
    intro j _
    by_cases hj : i = j
    · subst j
      simp [he]
    · have hentry : (0 : ℚ) ≤ (M.entry i j : ℚ) := by
        exact_mod_cast M.offdiag i j hj
      have hwj : (0 : ℚ) ≤ (w j : ℚ) := by
        have hj0 : (0 : ℤ) ≤ w j := hn j
        exact_mod_cast hj0
      change 0 ≤ (M.entry i j : ℚ) * (w j : ℚ)
      exact mul_nonneg hentry hwj
  have hd' : (3 : ℚ) ≤ (M.valency i : ℚ) := by exact_mod_cast hd
  linarith [M.log_feasible_row_bound hz hw i]

/-- Wahl's lower estimate [L] >= E', for any feasible cycle (not just
the least one), assuming positive numerical anticanonical coefficients
and the existence of a node. Enlarge the bad nonleaf set by its neighbors;
any newly included leaf has only one neighbor, so the set is closed. -/
theorem log_feasible_ge_inner (M : Intersection ι) {z : RCycle ι} {w : ICycle ι}
    (hc : M.CutConnected) (hz : M.IsAnticanonical z) (hpos : ∀ i, 0 < z i)
    (hnode : ∃ i, 3 ≤ M.valency i) (hw : M.Feasible (logClass z) w) :
    M.innerCycle ≤ w := by
  classical
  have hn := M.log_feasible_nonneg hpos hw
  let bad : ι → Prop := fun i => w i = 0 ∧ 2 ≤ M.valency i
  let s : Finset ι := Finset.univ.filter (fun i => bad i ∨ ∃ j, bad j ∧ M.Adjacent j i)
  have hs : ∀ i, i ∈ s ↔ bad i ∨ ∃ j, bad j ∧ M.Adjacent j i := by
    intro i
    simp [s]
  have hzmem : ∀ i ∈ s, w i = 0 := by
    intro i hi
    rcases (hs i).mp hi with hb | ⟨j,hb,hji⟩
    · exact hb.1
    · exact M.log_zero_neighbor hz hpos hw hb.1 hb.2 hji
  have hproper : s ≠ Finset.univ := by
    obtain ⟨i,hi⟩ := hnode
    intro he
    have hm : i ∈ s := by rw [he]; exact Finset.mem_univ _
    have hp := M.log_node_pos hz hpos hw hi
    rw [hzmem i hm] at hp
    exact (lt_irrefl _) hp
  have hclosed : ∀ i ∈ s, ∀ j, M.Adjacent i j → j ∈ s := by
    intro i hi j hij
    by_cases hb : bad i
    · exact (hs j).mpr (Or.inr ⟨i,hb,hij⟩)
    · rcases (hs i).mp hi with hb' | ⟨p,hp,hpi⟩
      · exact False.elim (hb hb')
      · by_cases he : j = p
        · subst j
          exact (hs p).mpr (Or.inl hp)
        · have hd := M.valency_ge_two hij (M.adjacent_symm hpi) he
          exact False.elim (hb ⟨hzmem i hi, hd⟩)
  have hempty : ¬ s.Nonempty := by
    intro he
    obtain ⟨i,hi,j,hj,hij⟩ := hc s he hproper
    have hne : i ≠ j := by
      intro h
      subst j
      exact hj hi
    exact hj (hclosed i hi j ⟨hne,hij⟩)
  intro i
  by_cases hd : 2 ≤ M.valency i
  · have hnot : w i ≠ 0 := by
      intro he
      exact hempty ⟨i,(hs i).mpr (Or.inl ⟨he,hd⟩)⟩
    have hp : 0 < w i := lt_of_le_of_ne (hn i) (Ne.symm hnot)
    change (if 2 ≤ M.valency i then 1 else 0) ≤ w i
    rw [if_pos hd]
    omega
  · change (if 2 ≤ M.valency i then 1 else 0) ≤ w i
    rw [if_neg hd]
    exact hn i

/-- Nonintegrality is unchanged by integral translation. -/
theorem nonintegral_sub (z : RCycle ι) (d : ICycle ι)
    (hn : ¬ ∃ x : ICycle ι, castCycle x = z) :
    ¬ ∃ x : ICycle ι, castCycle x = z - castCycle d := by
  rintro ⟨x,hx⟩
  apply hn
  refine ⟨x+d, ?_⟩
  rw [castCycle_add, hx]
  abel

def reducedCycle : ICycle ι := fun _ => 1

/-- Discharge the numerical hypotheses in the ordered-residue theorem
for the actual class L(-E'). The only positivity hypothesis is explicit:
it can be obtained from anticanonical_pos when all weights are <= -2
and at least one is strictly smaller. -/
theorem log_ordered_sequence (M : Intersection ι) {z : RCycle ι} {w : ICycle ι}
    (hc : M.CutConnected) (hz : M.IsAnticanonical z) (hpos : ∀ i, 0 < z i)
    (hnz : z ≠ 0) (hr : M.RationalNumerical) (hnode : ∃ i, 3 ≤ M.valency i)
    (hw : M.LeastFeasible (logClass z) w) :
    let b := logClass z - castCycle M.innerCycle
    UnitPath (M.NegativeStep b) 0 (cutoff b) ∧
    UnitPath (M.ZeroStep b) (cutoff b) (afterZero b) ∧
    UnitPath (M.PositiveStep b) (afterZero b) (w - M.innerCycle) := by
  dsimp only
  have hni := M.anticanonical_nonintegral hz hr (fun i => le_of_lt (hpos i)) hnz
  have he : castCycle (reducedCycle : ICycle ι) = fun _ => (1 : ℚ) := by
    funext i
    simp [reducedCycle]
  have hnlog : ¬ ∃ x : ICycle ι, castCycle x = logClass z := by
    unfold logClass
    rw [← he]
    exact nonintegral_sub z reducedCycle hni
  apply M.ordered_residue_sequence _ hc (M.least_translate hw M.innerCycle)
  · exact sub_nonneg.mpr (M.log_feasible_ge_inner hc hz hpos hnode hw.1)
  · exact nonintegral_sub _ _ hnlog

end Intersection

#print axioms Intersection.log_feasible_ge_inner
#print axioms Intersection.log_ordered_sequence

end QHD.Numerical
