import QHD.Lattice.MatrixBridge

/-! Count the crossings of the exceptional divisor using the two
construction moves and the permutation certificates of the realization. -/

namespace QHD.Lattice
open QHD.Numerical

variable {k : Kind} {g : Graph} {m : ℕ}

theorem Built.edge_count (b : Built k g m) : g.edges.length = g.passive.length := by
  induction b with
  | base => cases k <;> rfl
  | next b s ih =>
    cases s with
    | one r _ => simp only [blowupOne, List.length_cons, ih]
    | two r v d vs es rev _ hv he =>
      have a := hv.length_eq
      have c := he.length_eq
      simp only [blowupTwo, List.length_cons] at a c ⊢
      omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Intersection ι}

theorem Built.crossing_count (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    M.directedEdges.card + 2 = 2 * Fintype.card ι := by
  have v := R.vertices.length_eq
  have e := R.edges.length_eq
  simp at v e
  have h := b.edge_count
  omega

end QHD.Lattice

#print axioms QHD.Lattice.Built.edge_count
#print axioms QHD.Lattice.Built.crossing_count
