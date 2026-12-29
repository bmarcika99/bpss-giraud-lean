import QHD.Lattice.MatrixBridge

namespace QHD.Lattice

/-- All passive weights are at least two, and one is at least three. -/
def PassiveBounds (g : Graph) : Prop :=
  (∀ p ∈ g.passive, 2 ≤ p.2) ∧ ∃ p ∈ g.passive, 3 ≤ p.2

theorem Built.passiveBounds {k : Kind} {g : Graph} {m : ℕ}
    (b : Built k g m) : PassiveBounds g := by
  induction b with
  | base =>
    constructor
    · cases k <;> intro p hp <;> simp only [initial, List.mem_cons,
        List.not_mem_nil, or_false] at hp <;>
        rcases hp with rfl | rfl | rfl <;> norm_num
    · cases k
      · exact ⟨(1,3), by simp [initial], le_rfl⟩
      · exact ⟨(1,4), by simp [initial], by norm_num⟩
      · exact ⟨(1,6), by simp [initial], by norm_num⟩
  | next b s ih =>
    cases s with
    | one r _ =>
      obtain ⟨p,hp,hd⟩ := ih.2
      refine ⟨?_, p, List.mem_cons_of_mem _ hp, hd⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact ih.1 _ hq
    | two r v d vs es rev _ hv _ =>
      have hd : 2 ≤ d := ih.1 (v,d) (hv.mem_iff.mpr List.mem_cons_self)
      refine ⟨?_, (v,d+1), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        rcases List.mem_cons.mp hq with rfl | hq
        · change 2 ≤ d + 1
          omega
        · exact ih.1 _ (hv.mem_iff.mpr (List.mem_cons_of_mem _ hq))
      · change 3 ≤ d + 1
        omega

open QHD.Numerical

theorem abc_diagonal_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : Kind} {g : Graph} {m : ℕ} {M : Intersection ι}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (∀ i, M.entry i i ≤ -2) ∧ ∃ i, M.entry i i < -2 := by
  have ha : 2 ≤ k.finalWeight := by cases k <;> norm_num [Kind.finalWeight]
  obtain ⟨hb,p,hp,hp3⟩ := b.passiveBounds
  constructor
  · intro i
    have h : (R.label i, -M.entry i i) ∈ (g.active,k.finalWeight) :: g.passive :=
      R.vertices.mem_iff.mpr (List.mem_map.mpr ⟨i, by simp, rfl⟩)
    have h' : 2 ≤ -M.entry i i := by
      rcases List.mem_cons.mp h with he | hm
      · have he' : -M.entry i i = k.finalWeight := congrArg Prod.snd he
        omega
      · exact hb _ hm
    omega
  · obtain ⟨i,_,he⟩ := List.mem_map.mp
      (R.vertices.mem_iff.mp (List.mem_cons_of_mem _ hp))
    have he' : -M.entry i i = p.2 := congrArg Prod.snd he
    exact ⟨i, by omega⟩

end QHD.Lattice

#print axioms QHD.Lattice.abc_diagonal_bounds
