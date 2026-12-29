import QHD.Deformation.ExceptionalEuler
import QHD.Algebra.GraphBridge

/-! # The realized ABC graph is a tree

An edge-invariant predicate propagates from the active vertex through
either blow-up. This proves connectivity on the actual matrix indices.
The crossing count then rules out cycles. -/

namespace QHD.Lattice
open QHD.Numerical

variable {k : Kind} {g : Graph} {m : ℕ}

theorem Built.propagate (b : Built k g m) (p : Vertex → Prop)
    (step : ∀ e ∈ g.edges, p e.1 ↔ p e.2) (root : p g.active) :
    ∀ a ∈ g.passive, p a.1 := by
  induction b with
  | base =>
    have h₁ := step (0,1) (by cases k <;> simp [initial])
    have h₂ := step (0,2) (by cases k <;> simp [initial])
    have h₃ := step (0,3) (by cases k <;> simp [initial])
    intro a ha
    cases k <;> simp only [initial,List.mem_cons,List.not_mem_nil,or_false] at ha root <;>
      rcases ha with rfl | rfl | rfl
    all_goals first | exact h₁.mp root | exact h₂.mp root | exact h₃.mp root
  | @next g g' m c b s ih =>
    cases s with
    | one r _ =>
      have h : p g.active := (step (g.active,r) (by simp [blowupOne])).mpr root
      have hold := ih (fun e he => step e (by simp [blowupOne,he])) h
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h
      · exact hold a ha
    | two r v d vs es rev _ hv he =>
      have ha := step (g.active,r) (by simp [blowupTwo])
      have hv' := step (r,v) (by simp [blowupTwo])
      have h : p g.active := ha.mpr root
      have prev : ∀ e ∈ g.edges, p e.1 ↔ p e.2 := by
        intro e hm
        rcases List.mem_cons.mp (he.mem_iff.mp hm) with rfl | hm
        · cases rev
          · exact ha.trans hv'
          · exact (ha.trans hv').symm
        · exact step e (by simp [blowupTwo,hm])
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hv'.mp root
      · exact ih prev h a (hv.mem_iff.mpr (List.mem_cons_of_mem _ hm))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι}

theorem Built.realized_connected (b : Built k g m)
    (R : MatrixRealization g k.finalWeight M) : M.supportGraph.Connected := by
  classical
  have hm : (g.active,k.finalWeight) ∈ (g.active,k.finalWeight) :: g.passive :=
    List.mem_cons_self
  obtain ⟨i,_,hi⟩ := List.mem_map.mp (R.vertices.mem_iff.mp hm)
  have hi' : R.label i = g.active := congrArg Prod.fst hi
  let p : Vertex → Prop := fun v => ∃ j, R.label j = v ∧ M.supportGraph.Reachable i j
  have root : p g.active := ⟨i,hi',SimpleGraph.Reachable.refl _⟩
  have step : ∀ e ∈ g.edges, p e.1 ↔ p e.2 := by
    intro e he
    obtain ⟨⟨j,l⟩,hm,rfl⟩ := List.mem_map.mp
      (R.edges.mem_iff.mp (List.mem_append.mpr (Or.inl he)))
    have a : M.supportGraph.Adj j l := (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2
    change p (R.label j) ↔ p (R.label l)
    constructor
    · rintro ⟨x,hx,h⟩
      obtain rfl := R.label.injective hx
      exact ⟨l,rfl,h.trans a.reachable⟩
    · rintro ⟨x,hx,h⟩
      obtain rfl := R.label.injective hx
      exact ⟨j,rfl,h.trans a.symm.reachable⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable M.supportGraph).mpr ⟨i,?_⟩
  intro j
  have mem : (R.label j,-M.entry j j) ∈ (g.active,k.finalWeight) :: g.passive :=
    R.vertices.mem_iff.mpr (List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)
  have hj : p (R.label j) := by
    rcases List.mem_cons.mp mem with e | e
    · rw [show R.label j = g.active from congrArg Prod.fst e]
      exact root
    · exact b.propagate p step root _ e
  obtain ⟨x,hx,h⟩ := hj
  obtain rfl := R.label.injective hx
  exact h

theorem Built.realized_tree (b : Built k g m)
    (R : MatrixRealization g k.finalWeight M) : M.supportGraph.IsTree := by
  classical
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨b.realized_connected R,?_⟩
  have he : 2 * M.supportGraph.edgeFinset.card = M.directedEdges.card := by
    rw [M.supportGraph.two_mul_card_edgeFinset]
    apply congrArg Finset.card
    apply Finset.ext
    rintro ⟨x,y⟩
    simp only [Intersection.directedEdges, Finset.mem_filter] <;> rfl
  have h := b.crossing_count R
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,M.supportGraph.card_edgeSet]
  omega

end QHD.Lattice

#print axioms QHD.Lattice.Built.realized_connected
#print axioms QHD.Lattice.Built.realized_tree
