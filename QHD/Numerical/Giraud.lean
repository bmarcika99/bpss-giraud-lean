import QHD.Numerical.Intersection

/-! Bounded computation sequences and the least Giraud cycle. The algorithm
is abstracted as a unit-coefficient path so that its termination proof can
be reused for the ordered-residue sequence. -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Add one exceptional component. -/
def bump (x : ICycle ι) (i : ι) : ICycle ι := fun j => x j + if j = i then 1 else 0

@[simp] theorem bump_same (x : ICycle ι) (i : ι) : bump x i i = x i + 1 := by
  simp [bump]

@[simp] theorem bump_other (x : ICycle ι) {i j : ι} (h : j ≠ i) :
    bump x i j = x j := by simp [bump, h]

theorem le_bump (x : ICycle ι) (i : ι) : x ≤ bump x i := by
  intro j
  by_cases h : j = i <;> simp [bump, h]

theorem bump_le {x w : ICycle ι} {i : ι} (h : x ≤ w) (hi : x i < w i) :
    bump x i ≤ w := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [bump_same]
    omega
  · rw [bump_other x he]
    exact h j

def mass (x : ICycle ι) : ℤ := ∑ i, x i

theorem mass_mono {x w : ICycle ι} (h : x ≤ w) : mass x ≤ mass w :=
  Finset.sum_le_sum (fun i _ => h i)

@[simp] theorem mass_bump (x : ICycle ι) (i : ι) : mass (bump x i) = mass x + 1 := by
  classical
  simp [mass, bump, Finset.sum_add_distrib]

/-- A finite sequence of unit additions, each satisfying a predicate p. -/
inductive UnitPath (p : ICycle ι → ι → Prop) : ICycle ι → ICycle ι → Prop where
  | nil (x) : UnitPath p x x
  | cons {x z} (i : ι) : p x i → UnitPath p (bump x i) z → UnitPath p x z

namespace UnitPath

theorem mono {p q : ICycle ι → ι → Prop} {x z : ICycle ι}
    (h : UnitPath p x z) (hpq : ∀ a i, p a i → q a i) : UnitPath q x z := by
  induction h with
  | nil x => exact .nil x
  | cons i hi _ ih => exact .cons i (hpq _ i hi) ih

theorem increasing {p : ICycle ι → ι → Prop} {x z : ICycle ι}
    (h : UnitPath p x z) : x ≤ z := by
  induction h with
  | nil x => exact le_rfl
  | cons i _ _ ih => exact (le_bump _ i).trans ih

theorem append {p : ICycle ι → ι → Prop} {x y z : ICycle ι}
    (h : UnitPath p x y) (g : UnitPath p y z) : UnitPath p x z := by
  induction h with
  | nil x => exact g
  | cons i hi _ ih => exact .cons i hi (ih g)

end UnitPath

/-- Termination of a bounded unit-addition algorithm. Its only hypothesis
is progress at every nonterminal state in the interval [lo, hi]. -/
theorem bounded_path (p : ICycle ι → ι → Prop) (stop : ICycle ι → Prop)
    (lo hi : ICycle ι)
    (progress : ∀ x, lo ≤ x → x ≤ hi → ¬ stop x →
      ∃ i, p x i ∧ bump x i ≤ hi)
    (start : ICycle ι) (hl : lo ≤ start) (hu : start ≤ hi) :
    ∃ z, UnitPath p start z ∧ stop z ∧ z ≤ hi := by
  classical
  have aux : ∀ n : ℕ, ∀ x, lo ≤ x → x ≤ hi →
      mass hi - mass x ≤ (n : ℤ) → ∃ z, UnitPath p x z ∧ stop z ∧ z ≤ hi := by
    intro n
    induction n with
    | zero =>
      intro x hx hy hb
      by_cases hs : stop x
      · exact ⟨x, .nil x, hs, hy⟩
      · obtain ⟨i, hp, hi'⟩ := progress x hx hy hs
        have hm := mass_mono hi'
        rw [mass_bump] at hm
        omega
    | succ n ih =>
      intro x hx hy hb
      by_cases hs : stop x
      · exact ⟨x, .nil x, hs, hy⟩
      · obtain ⟨i, hp, hi'⟩ := progress x hx hy hs
        have hb' : mass hi - mass (bump x i) ≤ (n : ℤ) := by
          rw [mass_bump]
          omega
        obtain ⟨z, hz, hstop, hz'⟩ := ih (bump x i) (hx.trans (le_bump x i)) hi' hb'
        exact ⟨z, .cons i hp hz, hstop, hz'⟩
  exact aux (mass hi - mass start).toNat start hl hu (by omega)

/-- The special case with an exact target rather than a stopping predicate. -/
theorem path_to_target (p : ICycle ι → ι → Prop) (lo hi : ICycle ι)
    (progress : ∀ x, lo ≤ x → x ≤ hi → x ≠ hi →
      ∃ i, p x i ∧ bump x i ≤ hi)
    (hl : lo ≤ hi) : UnitPath p lo hi := by
  obtain ⟨z, hz, he, _⟩ := bounded_path p (fun x => x = hi) lo hi
    progress lo le_rfl hl
  subst z
  exact hz

namespace Intersection

/-- Feasibility is precisely the Giraud inequality W E_i ≤ b E_i. -/
def Feasible (M : Intersection ι) (b : RCycle ι) (w : ICycle ι) : Prop :=
  ∀ i, M.row (castCycle w - b) i ≤ 0

def Permitted (M : Intersection ι) (b : RCycle ι) (x : ICycle ι) (i : ι) : Prop :=
  0 < M.row (castCycle x - b) i

def LeastFeasible (M : Intersection ι) (b : RCycle ι) (w : ICycle ι) : Prop :=
  M.Feasible b w ∧ ∀ u, M.Feasible b u → w ≤ u

def ceilCycle (b : RCycle ι) : ICycle ι := fun i => Int.ceil (b i)

theorem feasible_ge (M : Intersection ι) {b : RCycle ι} {w : ICycle ι}
    (h : M.Feasible b w) : ∀ i, b i ≤ (w i : ℚ) := by
  have hh := M.cone_nonneg (castCycle w - b) h
  intro i
  have hi := hh i
  change 0 ≤ (w i : ℚ) - b i at hi
  linarith

theorem ceil_le_feasible (M : Intersection ι) {b : RCycle ι} {w : ICycle ι}
    (h : M.Feasible b w) : ceilCycle b ≤ w := by
  intro i
  exact Int.ceil_le.mpr (M.feasible_ge h i)

/-- A permitted addition cannot cross ANY feasible upper cycle. -/
theorem permitted_lt (M : Intersection ι) {b : RCycle ι} {x w : ICycle ι} {i : ι}
    (hw : M.Feasible b w) (hx : x ≤ w) (hp : M.Permitted b x i) : x i < w i := by
  by_contra hn
  have he : x i = w i := le_antisymm (hx i) (le_of_not_gt hn)
  have hcmp : M.row (castCycle x - b) i ≤ M.row (castCycle w - b) i := by
    apply M.row_le_of_eq
    · intro j
      change (x j : ℚ) - b j ≤ (w j : ℚ) - b j
      exact sub_le_sub_right (by exact_mod_cast hx j) _
    · change (x i : ℚ) - b i = (w i : ℚ) - b i
      rw [he]
  exact (not_lt_of_ge (hcmp.trans (hw i))) hp

theorem path_le_feasible (M : Intersection ι) {b : RCycle ι} {x z w : ICycle ι}
    (h : UnitPath (M.Permitted b) x z) (hw : M.Feasible b w) (hx : x ≤ w) : z ≤ w := by
  induction h with
  | nil x => exact hx
  | cons i hp _ ih => exact ih (bump_le hx (M.permitted_lt hw hx hp))

theorem exists_permitted_of_not_feasible (M : Intersection ι) (b : RCycle ι)
    (x : ICycle ι) (h : ¬ M.Feasible b x) : ∃ i, M.Permitted b x i := by
  classical
  by_contra hn
  apply h
  intro i
  exact le_of_not_gt (fun hi => hn ⟨i, hi⟩)

/-- Given any feasible upper bound, the algorithm produces the global
least feasible integral cycle, not merely a minimum in the search interval.
The existence of a feasible upper bound for every negative definite lattice
is isolated below as a separate linear algebra obligation. -/
theorem giraud_exists_of_bound (M : Intersection ι) (b : RCycle ι) (u : ICycle ι)
    (hu : M.Feasible b u) : ∃ w, M.LeastFeasible b w ∧
      UnitPath (M.Permitted b) (ceilCycle b) w := by
  classical
  have progress : ∀ x, ceilCycle b ≤ x → x ≤ u → ¬ M.Feasible b x →
      ∃ i, M.Permitted b x i ∧ bump x i ≤ u := by
    intro x _ hx hnf
    obtain ⟨i, hp⟩ := M.exists_permitted_of_not_feasible b x hnf
    exact ⟨i, hp, bump_le hx (M.permitted_lt hu hx hp)⟩
  obtain ⟨w, hp, hw, _⟩ := bounded_path (M.Permitted b) (M.Feasible b)
    (ceilCycle b) u progress (ceilCycle b) le_rfl (M.ceil_le_feasible hu)
  refine ⟨w, ⟨hw, ?_⟩, hp⟩
  intro v hv
  exact M.path_le_feasible hp hv (M.ceil_le_feasible hv)

theorem giraud_unique (M : Intersection ι) {b : RCycle ι} {u w : ICycle ι}
    (hu : M.LeastFeasible b u) (hw : M.LeastFeasible b w) : u = w :=
  le_antisymm (hu.2 _ hw.1) (hw.2 _ hu.1)

/-- Computation sequence from any integral lower cycle to the Giraud cycle. -/
theorem path_to_giraud (M : Intersection ι) {b : RCycle ι} {x w : ICycle ι}
    (hw : M.LeastFeasible b w) (hx : x ≤ w) : UnitPath (M.Permitted b) x w := by
  classical
  apply path_to_target (M.Permitted b) x w _ hx
  intro y _ hy hne
  have hnf : ¬ M.Feasible b y := by
    intro hf
    exact hne (le_antisymm hy (hw.2 y hf))
  obtain ⟨i, hi⟩ := M.exists_permitted_of_not_feasible b y hnf
  exact ⟨i, hi, bump_le hy (M.permitted_lt hw.1 hy hi)⟩

end Intersection

#print axioms bounded_path
#print axioms Intersection.giraud_exists_of_bound
#print axioms Intersection.giraud_unique
#print axioms Intersection.path_to_giraud

end QHD.Numerical
