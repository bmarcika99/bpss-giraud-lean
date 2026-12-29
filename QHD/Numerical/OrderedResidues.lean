import QHD.Numerical.Feasibility

/-! BPSS §3.1: the computation sequence can be ordered by the signs of
its residues. We work after translation by E', so the initial cycle is 0
and the numerical class is b = c1(L(-E')). -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Intersection

def residue (b : RCycle ι) (x : ICycle ι) (i : ι) : ℚ := (x i : ℚ) - b i

def cutoff (b : RCycle ι) : ICycle ι := fun i => max 0 (Int.ceil (b i))

noncomputable def afterZero (b : RCycle ι) : ICycle ι :=
  fun i => cutoff b i + if residue b (cutoff b) i = 0 then 1 else 0

theorem cutoff_nonneg (b : RCycle ι) : 0 ≤ cutoff b := by
  intro i
  exact le_max_left _ _

theorem cutoff_residue_nonneg (b : RCycle ι) (i : ι) : 0 ≤ residue b (cutoff b) i := by
  have h : b i ≤ (Int.ceil (b i) : ℚ) := Int.le_ceil _
  have h' : (Int.ceil (b i) : ℚ) ≤ (cutoff b i : ℚ) := by
    exact_mod_cast (le_max_right (0 : ℤ) (Int.ceil (b i)))
  unfold residue
  linarith

theorem cutoff_le_afterZero (b : RCycle ι) : cutoff b ≤ afterZero b := by
  classical
  intro i
  by_cases h : residue b (cutoff b) i = 0 <;> simp [afterZero, h]

theorem afterZero_residue_pos (b : RCycle ι) (i : ι) : 0 < residue b (afterZero b) i := by
  classical
  have h := cutoff_residue_nonneg b i
  by_cases he : residue b (cutoff b) i = 0
  · have htop : afterZero b i = cutoff b i + 1 := by
      simp only [afterZero, he, if_true]
    change 0 < (afterZero b i : ℚ) - b i
    rw [htop, Int.cast_add, Int.cast_one]
    change (cutoff b i : ℚ) - b i = 0 at he
    linarith only [he]
  · have hp : 0 < residue b (cutoff b) i := lt_of_le_of_ne h (Ne.symm he)
    have htop : afterZero b i = cutoff b i := by
      simp only [afterZero, he, if_false, add_zero]
    unfold residue at hp ⊢
    rw [htop]
    exact hp

theorem residue_mono (b : RCycle ι) {x y : ICycle ι} (h : x ≤ y) (i : ι) :
    residue b x i ≤ residue b y i := by
  unfold residue
  exact sub_le_sub_right (by exact_mod_cast h i) _

theorem cutoff_le_of_nonneg_bound {b : RCycle ι} {w : ICycle ι}
    (hw : 0 ≤ w) (hb : ∀ i, b i ≤ (w i : ℚ)) : cutoff b ≤ w := by
  intro i
  exact max_le (hw i) (Int.ceil_le.mpr (hb i))

theorem afterZero_le_of_strict_bound {b : RCycle ι} {w : ICycle ι}
    (hw : 0 ≤ w) (hb : ∀ i, 0 < residue b w i) : afterZero b ≤ w := by
  classical
  have hc : cutoff b ≤ w := cutoff_le_of_nonneg_bound hw (fun i => by
    have h := hb i
    unfold residue at h
    linarith)
  intro i
  by_cases he : residue b (cutoff b) i = 0
  · have hlt : cutoff b i < w i := by
      have hp := hb i
      unfold residue at he hp
      exact_mod_cast (show (cutoff b i : ℚ) < (w i : ℚ) by linarith)
    simp only [afterZero, he, if_true]
    omega
  · simpa [afterZero, he] using hc i

def NegativeStep (M : Intersection ι) (b : RCycle ι) (x : ICycle ι) (i : ι) : Prop :=
  M.Permitted b x i ∧ residue b x i < 0

def ZeroStep (M : Intersection ι) (b : RCycle ι) (x : ICycle ι) (i : ι) : Prop :=
  M.Permitted b x i ∧ residue b x i = 0

def PositiveStep (M : Intersection ι) (b : RCycle ι) (x : ICycle ι) (i : ι) : Prop :=
  M.Permitted b x i ∧ 0 < residue b x i

/-- First phase: reach the positive ceiling by negative-residue steps. -/
theorem negative_phase (M : Intersection ι) (b : RCycle ι) :
    UnitPath (M.NegativeStep b) 0 (cutoff b) := by
  classical
  apply path_to_target (M.NegativeStep b) 0 (cutoff b) _ (cutoff_nonneg b)
  intro x hx hu hne
  have hex : ∃ i, x i < cutoff b i := by
    by_contra hn
    apply hne
    funext i
    exact le_antisymm (hu i) (le_of_not_gt (fun h => hn ⟨i,h⟩))
  have hpos : ∃ i, 0 < (b - castCycle x) i := by
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have hlt : x i < Int.ceil (b i) := by
      by_contra h
      exact (not_lt_of_ge (max_le (hx i) (le_of_not_gt h))) hi
    have hb := Int.lt_ceil.mp hlt
    change 0 < b i - (x i : ℚ)
    linarith
  obtain ⟨i, hi, hr⟩ := M.exists_positive_negative_row (b - castCycle x) hpos
  change 0 < b i - (x i : ℚ) at hi
  have hr' : M.Permitted b x i := by
    unfold Permitted
    rw [M.row_sub]
    rw [M.row_sub] at hr
    linarith
  have hres : residue b x i < 0 := by unfold residue; linarith
  have hlt : x i < cutoff b i :=
    (Int.lt_ceil.mpr (show (x i : ℚ) < b i by linarith)).trans_le (le_max_right _ _)
  exact ⟨i, ⟨hr', hres⟩, bump_le hu hlt⟩

/-- At intermediate zero-phase cycles, exactly the still-unadded vertices
have zero residue. -/
theorem zero_phase_residue_iff (b : RCycle ι) {x : ICycle ι}
    (hl : cutoff b ≤ x) (hu : x ≤ afterZero b) (i : ι) :
    residue b x i = 0 ↔ x i < afterZero b i := by
  classical
  have hc := cutoff_residue_nonneg b i
  have hm := residue_mono b hl i
  by_cases he : residue b (cutoff b) i = 0
  · have htop : afterZero b i = cutoff b i + 1 := by simp [afterZero, he]
    have hlo := hl i
    have hhi := hu i
    rw [htop] at hhi ⊢
    unfold residue at he ⊢
    constructor
    · intro hz
      have hEq : x i = cutoff b i := by
        exact_mod_cast (show (x i : ℚ) = (cutoff b i : ℚ) by linarith)
      omega
    · intro hlt
      have hEq : x i = cutoff b i :=
        le_antisymm (Int.le_of_lt_add_one hlt) (hl i)
      rw [hEq]
      exact he
  · have htop : afterZero b i = cutoff b i := by simp [afterZero, he]
    have hEq : x i = cutoff b i := le_antisymm (by simpa [htop] using hu i) (hl i)
    have hres : residue b x i = residue b (cutoff b) i := by
      unfold residue
      rw [hEq]
    rw [hres, htop, hEq]
    simp [he]

/-- Second phase: add every zero-residue component exactly once. A positive
boundary is guaranteed by connectedness and the existence of at least one
strictly positive residue at the cutoff. -/
theorem zero_phase (M : Intersection ι) (b : RCycle ι) (hc : M.CutConnected)
    (hboundary : ∃ i, 0 < residue b (cutoff b) i) :
    UnitPath (M.ZeroStep b) (cutoff b) (afterZero b) := by
  classical
  apply path_to_target (M.ZeroStep b) (cutoff b) (afterZero b) _ (cutoff_le_afterZero b)
  intro x hl hu hne
  let s : Finset ι := Finset.univ.filter (fun i => x i < afterZero b i)
  have hs : s.Nonempty := by
    by_contra h
    apply hne
    funext i
    refine le_antisymm (hu i) (le_of_not_gt ?_)
    intro hi
    exact h ⟨i, by simp [s, hi]⟩
  have hproper : s ≠ Finset.univ := by
    obtain ⟨i, hi⟩ := hboundary
    intro h
    have hm : i ∈ s := by rw [h]; exact Finset.mem_univ i
    have hlt : x i < afterZero b i := by simpa [s] using hm
    have he := (zero_phase_residue_iff b hl hu i).mpr hlt
    have hh := residue_mono b hl i
    linarith
  obtain ⟨i, hi, j, hj, hij⟩ := hc s hs hproper
  have hi' : x i < afterZero b i := by simpa [s] using hi
  have hj' : ¬ x j < afterZero b j := by simpa [s] using hj
  have hzero := (zero_phase_residue_iff b hl hu i).mpr hi'
  have hn : ∀ a, 0 ≤ residue b x a := fun a =>
    (cutoff_residue_nonneg b a).trans (residue_mono b hl a)
  have hpos : 0 < residue b x j := by
    refine lt_of_le_of_ne (hn j) ?_
    intro h
    exact hj' ((zero_phase_residue_iff b hl hu j).mp h.symm)
  have hp : M.Permitted b x i := by
    exact M.row_pos_at_zero (castCycle x - b) hn hzero hpos hij
  exact ⟨i, ⟨hp, hzero⟩, bump_le hu hi'⟩

/-- Third phase: all remaining steps have positive residue. -/
theorem positive_phase (M : Intersection ι) (b : RCycle ι) {w : ICycle ι}
    (hw : M.LeastFeasible b w) (hbound : afterZero b ≤ w) :
    UnitPath (M.PositiveStep b) (afterZero b) w := by
  classical
  apply path_to_target (M.PositiveStep b) (afterZero b) w _ hbound
  intro x hl hu hne
  have hnf : ¬ M.Feasible b x := by
    intro h
    exact hne (le_antisymm hu (hw.2 x h))
  obtain ⟨i, hi⟩ := M.exists_permitted_of_not_feasible b x hnf
  have hres : 0 < residue b x i :=
    (afterZero_residue_pos b i).trans_le (residue_mono b hl i)
  exact ⟨i, ⟨hi, hres⟩, bump_le hu (M.permitted_lt hw.1 hu hi)⟩

/-- The strict terminal-residue and boundary hypotheses are consequences
of nonintegrality of b, once the least feasible cycle is effective. Nonintegrality is an explicit hypothesis, later discharged using
the numerical anticanonical cycle and rationality. -/
theorem ordered_residue_sequence (M : Intersection ι) (b : RCycle ι) {w : ICycle ι}
    (hc : M.CutConnected) (hw : M.LeastFeasible b w) (heff : 0 ≤ w)
    (hnonint : ¬ ∃ x : ICycle ι, castCycle x = b) :
    UnitPath (M.NegativeStep b) 0 (cutoff b) ∧
    UnitPath (M.ZeroStep b) (cutoff b) (afterZero b) ∧
    UnitPath (M.PositiveStep b) (afterZero b) w := by
  classical
  have hneq : castCycle w - b ≠ 0 := by
    intro h
    exact hnonint ⟨w, sub_eq_zero.mp h⟩
  have hstrict : ∀ i, 0 < residue b w i := M.cone_strict hc (castCycle w - b) hw.1 hneq
  have hboundary : ∃ i, 0 < residue b (cutoff b) i := by
    by_contra h
    apply hnonint
    refine ⟨cutoff b, ?_⟩
    funext i
    have hn := cutoff_residue_nonneg b i
    have hle : residue b (cutoff b) i ≤ 0 := le_of_not_gt (fun hp => h ⟨i,hp⟩)
    change (cutoff b i : ℚ) = b i
    unfold residue at hn hle
    linarith
  exact ⟨M.negative_phase b, M.zero_phase b hc hboundary,
    M.positive_phase b hw (afterZero_le_of_strict_bound heff hstrict)⟩

end Intersection

#print axioms Intersection.negative_phase
#print axioms Intersection.zero_phase
#print axioms Intersection.positive_phase
#print axioms Intersection.ordered_residue_sequence

end QHD.Numerical
