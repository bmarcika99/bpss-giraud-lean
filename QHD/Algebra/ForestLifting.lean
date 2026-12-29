import QHD.Algebra.ForestGauge

/-! # Simultaneous lifting over a forest

A leaf has at most one neighbour in the remaining forest. Match the
given pair at that edge, then multiply the correction by separators at
the non-neighbours. This works over an arbitrary commutative ring and
does not impose a simultaneous Chinese remainder hypothesis. -/

namespace QHD.Algebra

universe u v w

variable {ι : Type v} [DecidableEq ι] {R : Type u} [CommRing R]
    {T : Type w} [AddCommGroup T] [Module R T]
    {N : ι → Type w} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {adj : ι → ι → Prop} (p : ∀ i, T →ₗ[R] N i)

/-- A scalar equal to one on the first component and zero on the second. -/
def SeparatedAway (adj : ι → ι → Prop) : Prop :=
  ∀ i j, i ≠ j → ¬ adj i j → ∃ c : R,
    (∀ x, p i (c • x) = p i x) ∧ (∀ x, p j (c • x) = 0)

/-- Preserve the chosen component and kill the correction on the remaining forest. -/
theorem localize_correction (sep : SeparatedAway p adj)
    (i : ι) (s : Finset ι) (hi : i ∉ s) (x : T)
    (h : ∀ j ∈ s, adj i j → p j x = 0) :
    ∃ z, p i z = p i x ∧ (∀ j ∈ s, p j z = 0) ∧
      ∀ k, p k x = 0 → p k z = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,rfl,by simp,fun _ e => e⟩
  | @insert j s hj ih =>
    have hne : i ≠ j := by
      intro e
      subst j
      exact hi (Finset.mem_insert_self _ _)
    obtain ⟨y,hy,hy',keep⟩ := ih (fun h => hi (Finset.mem_insert_of_mem h))
      (fun k hk => h k (Finset.mem_insert_of_mem hk))
    by_cases e : adj i j
    · refine ⟨y,hy,?_,keep⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with hkj|hks
      · subst k
        exact keep j (h j (Finset.mem_insert_self _ _) e)
      · exact hy' k hks
    · obtain ⟨c,hc,hj'⟩ := sep i j hne e
      refine ⟨c • y,(hc y).trans hy,?_,?_⟩
      · intro k hk
        rcases Finset.mem_insert.mp hk with hkj|hks
        · subst k
          exact hj' y
        · rw [map_smul,hy' k hks,smul_zero]
      · intro k hk
        rw [map_smul,keep k hk,smul_zero]

theorem forest_lifting (forest : LeafPeelable adj) (sep : SeparatedAway p adj)
    (onto : ∀ i, Function.Surjective (p i)) (s : Finset ι) (y : ∀ i, N i)
    (pair : ∀ i ∈ s, ∀ j ∈ s, adj i j → ∃ z, p i z = y i ∧ p j z = y j) :
    ∃ z, ∀ i ∈ s, p i z = y i := by
  classical
  have aux (n : ℕ) : ∀ t : Finset ι, t.card ≤ n → t ⊆ s →
      ∃ z, ∀ i ∈ t, p i z = y i := by
    induction n with
    | zero =>
      intro t ht _
      have h := Finset.card_eq_zero.mp (show t.card = 0 by omega)
      subst t
      exact ⟨0,by simp⟩
    | succ n ih =>
      intro t ht sub
      by_cases empty : t = ∅
      · subst t
        exact ⟨0,by simp⟩
      obtain ⟨i,hi,leaf⟩ := forest t (Finset.nonempty_iff_ne_empty.mpr empty)
      have small : (t.erase i).card ≤ n := by
        rw [Finset.card_erase_of_mem hi]
        omega
      obtain ⟨v,hv⟩ := ih (t.erase i) small (fun _ hk => sub (Finset.mem_of_mem_erase hk))
      have step : ∃ w, p i w = y i ∧ ∀ j ∈ t.erase i, adj i j → p j w = y j := by
        by_cases h : ∃ j ∈ t.erase i, adj i j
        · obtain ⟨j,hj,e⟩ := h
          have hj' := Finset.mem_of_mem_erase hj
          obtain ⟨w,hw,hw'⟩ := pair i (sub hi) j (sub hj') e
          refine ⟨w,hw,?_⟩
          intro k hk ek
          have eq := leaf k (Finset.mem_of_mem_erase hk) j hj' ek e
          subst k
          exact hw'
        · obtain ⟨w,hw⟩ := onto i (y i)
          exact ⟨w,hw,fun j hj e => (h ⟨j,hj,e⟩).elim⟩
      obtain ⟨w,hw,hw'⟩ := step
      obtain ⟨u,hu,hu',_⟩ := localize_correction p sep i (t.erase i)
        (by simp) (w-v) (by
          intro j hj e
          rw [map_sub,hw' j hj e,hv j hj,sub_self])
      refine ⟨u+v,?_⟩
      intro k hk
      by_cases e : k = i
      · subst k
        rw [map_add,hu,map_sub,sub_add_cancel,hw]
      · have hk' := Finset.mem_erase.mpr ⟨e,hk⟩
        rw [map_add,hu' k hk',zero_add,hv k hk']
  exact aux s.card s le_rfl (fun _ h => h)

/-- The two-branch condition is equality modulo the sum of the kernels.
It may therefore be verified by computing a single crossing fibre. -/
theorem pair_lift_iff (i j : ι) (x y : T) :
    (∃ z, p i z = p i x ∧ p j z = p j y) ↔
      x-y ∈ LinearMap.ker (p i) ⊔ LinearMap.ker (p j) := by
  constructor
  · rintro ⟨z,hi,hj⟩
    exact Submodule.mem_sup.mpr ⟨x-z,LinearMap.mem_ker.mpr (by rw [map_sub,hi,sub_self]),
      z-y,LinearMap.mem_ker.mpr (by rw [map_sub,hj,sub_self]),sub_add_sub_cancel _ _ _⟩
  · intro h
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp h
    have hu : x-a = y+b := by rw [← sub_eq_zero,show x-a-(y+b) = (x-y)-(a+b) by abel,e,sub_self]
    refine ⟨x-a,?_,?_⟩
    · rw [map_sub,LinearMap.mem_ker.mp ha,sub_zero]
    · rw [hu,map_add,LinearMap.mem_ker.mp hb,add_zero]

end QHD.Algebra

#print axioms QHD.Algebra.forest_lifting
#print axioms QHD.Algebra.pair_lift_iff
