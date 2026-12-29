import QHD.Lattice.Construction
import QHD.Numerical.ResolutionWeights

/-! Relate the list-based ABC construction to an actual finite intersection
matrix. The realization certificate records only vertex labels, diagonal
weights and the directed edge list. It does NOT assume the equality of
quadratic functions or framing sums: those are proved below. -/

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Twice the logarithmic Giraud quadratic function on an integral cycle. -/
def logQuadraticTwice (M : Intersection ι) (x : ICycle ι) : ℤ :=
  ∑ i, (x i * M.irow x i + (-M.entry i i + 2 * M.valency i - 6) * x i)

def matrixFramingSum (M : Intersection ι) : ℤ := ∑ i, (-M.entry i i - 3)

theorem offWeight_symm (M : Intersection ι) (i j : ι) :
    M.offWeight i j = M.offWeight j i := by
  by_cases h : i = j
  · subst j; rfl
  · simp [offWeight, h, Ne.symm h, M.symm i j]

theorem irow_split_diag (M : Intersection ι) (x : ICycle ι) (i : ι) :
    M.irow x i = M.entry i i * x i + ∑ j, M.offWeight i j * x j := by
  classical
  unfold irow
  calc
    (∑ j, M.entry i j * x j) = ∑ j,
        ((if j = i then M.entry i i * x i else 0) + M.offWeight i j * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; simp [offWeight]
      · simp [offWeight, h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- The diagonal vertex contributions and the directed edge contributions.
Each undirected edge contributes twice, including to the valency term. -/
theorem logQuadraticTwice_split (M : Intersection ι) (x : ICycle ι) :
    M.logQuadraticTwice x =
      (∑ i, QHD.Lattice.vertexTerm (-M.entry i i) (x i)) +
      ∑ i, ∑ j, M.offWeight i j * (x i * x j + x i + x j) := by
  classical
  have hrow (i : ι) :
      x i * M.irow x i + (-M.entry i i + 2 * M.valency i - 6) * x i =
      QHD.Lattice.vertexTerm (-M.entry i i) (x i) +
      ∑ j, M.offWeight i j * (x i * x j + 2 * x i) := by
    rw [M.irow_split_diag]
    unfold QHD.Lattice.vertexTerm valency
    have he : (∑ j, M.offWeight i j * (x i * x j + 2 * x i)) =
        x i * (∑ j, M.offWeight i j * x j) +
        (2 * x i) * (∑ j, M.offWeight i j) := by
      calc
        _ = ∑ j, (x i * (M.offWeight i j * x j) + (2 * x i) * M.offWeight i j) := by
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [he]
    ring
  have hsym : (∑ i, ∑ j, M.offWeight i j * x j) =
      ∑ i, ∑ j, M.offWeight i j * x i := by
    calc
      _ = ∑ j, ∑ i, M.offWeight i j * x j := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [M.offWeight_symm j i]
  have he : (∑ i, ∑ j, M.offWeight i j * (x i * x j + 2*x i)) =
      ∑ i, ∑ j, M.offWeight i j * (x i * x j + x i + x j) := by
    have hleft : (∑ i, ∑ j, M.offWeight i j * (x i * x j + 2*x i)) =
        (∑ i, ∑ j, M.offWeight i j * (x i * x j)) +
        (∑ i, ∑ j, M.offWeight i j * x i) +
        (∑ i, ∑ j, M.offWeight i j * x i) := by
      calc
        _ = ∑ i, ∑ j, ((M.offWeight i j * (x i * x j) + M.offWeight i j * x i) +
            M.offWeight i j * x i) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hright : (∑ i, ∑ j, M.offWeight i j * (x i * x j + x i + x j)) =
        (∑ i, ∑ j, M.offWeight i j * (x i * x j)) +
        (∑ i, ∑ j, M.offWeight i j * x i) +
        (∑ i, ∑ j, M.offWeight i j * x j) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hleft, hright, hsym]
  unfold logQuadraticTwice
  simp only [hrow, Finset.sum_add_distrib]
  rw [he]

/-- The directed edge set, including both orientations of each edge. -/
noncomputable def directedEdges (M : Intersection ι) : Finset (ι × ι) := by
  classical
  exact (Finset.univ : Finset (ι × ι)).filter (fun p => M.Adjacent p.1 p.2)

theorem directed_sum_eq (M : Intersection ι) (simple : ∀ i j,
    M.Adjacent i j → M.offWeight i j = 1) (x : ICycle ι) :
    (∑ p ∈ M.directedEdges, (x p.1 * x p.2 + x p.1 + x p.2)) =
      ∑ i, ∑ j, M.offWeight i j * (x i * x j + x i + x j) := by
  classical
  unfold directedEdges
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : M.Adjacent i j
  · simp [h, simple i j h]
  · have hz : M.offWeight i j = 0 := by
      by_cases he : i = j
      · simp [offWeight, he]
      · have hn := M.offdiag i j he
        have hnp : ¬ 0 < M.entry i j := fun hp => h ⟨he,hp⟩
        have hz' : M.entry i j = 0 := le_antisymm (le_of_not_gt hnp) hn
        simp [offWeight, he, hz']
    simp [h, hz]

end QHD.Numerical.Intersection

namespace QHD.Lattice
open QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A graph certificate represents a given matrix if the weighted vertex
list enumerates its diagonal, and its oriented edges, doubled by reversal,
enumerate the actual directed edges without multiplicities. This is a
combinatorial interface, not a quadratic-form assumption. -/
structure MatrixRealization (g : Graph) (k : ℤ) (M : Intersection ι) where
  label : ι ↪ Vertex
  vertices : ((g.active,k) :: g.passive).Perm
    ((Finset.univ : Finset ι).toList.map (fun i => (label i, -M.entry i i)))
  edges : (g.edges ++ g.edges.map Prod.swap).Perm
    (M.directedEdges.toList.map (fun p => (label p.1, label p.2)))
  simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1

noncomputable def MatrixRealization.liftCycle {g : Graph} {k : ℤ} {M : Intersection ι}
    (R : MatrixRealization g k M) (x : ICycle ι) : Cycle :=
  Function.extend R.label x (fun _ => 0)

@[simp] theorem MatrixRealization.liftCycle_label {g : Graph} {k : ℤ} {M : Intersection ι}
    (R : MatrixRealization g k M) (x : ICycle ι) (i : ι) :
    R.liftCycle x (R.label i) = x i :=
  R.label.injective.extend_apply x (fun _ => 0) i

def halfEdgeEval (D : Cycle) (e : Edge) : ℤ :=
  D e.1 * D e.2 + D e.1 + D e.2

theorem double_oriented_edge_sum (D : Cycle) (es : List Edge) :
    ((es ++ es.map Prod.swap).map (halfEdgeEval D)).sum = (es.map (edgeEval D)).sum := by
  simp only [List.map_append, List.sum_append, List.map_map]
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [List.map_cons, List.sum_cons, Function.comp_apply]
    have he : halfEdgeEval D (a,b) + halfEdgeEval D (Prod.swap (a,b)) = edgeEval D (a,b) := by
      simp [halfEdgeEval, edgeEval, edgeTerm, Prod.swap] <;> ring
    omega

/-- The list and matrix quadratic functions agree for every cycle. -/
theorem MatrixRealization.quadratic_eq {g : Graph} {k : ℤ} {M : Intersection ι}
    (R : MatrixRealization g k M) (x : ICycle ι) :
    q2 g k (R.liftCycle x) = M.logQuadraticTwice x := by
  classical
  let D := R.liftCycle x
  have hv := (R.vertices.map (vertexEval D)).sum_eq
  simp only [List.map_cons, List.sum_cons, List.map_map] at hv
  rw [Finset.sum_map_toList] at hv
  have he := (R.edges.map (halfEdgeEval D)).sum_eq
  rw [double_oriented_edge_sum, List.map_map, Finset.sum_map_toList] at he
  have hv' : vertexTerm k (D g.active) + (g.passive.map (vertexEval D)).sum =
      ∑ i, vertexTerm (-M.entry i i) (x i) := by
    simpa [vertexEval, D, Function.comp_def] using hv
  have he' : (g.edges.map (edgeEval D)).sum =
      ∑ p ∈ M.directedEdges, (x p.1 * x p.2 + x p.1 + x p.2) := by
    simpa [halfEdgeEval, D, Function.comp_def] using he
  change vertexTerm k (D g.active) + (g.passive.map (vertexEval D)).sum +
    (g.edges.map (edgeEval D)).sum = M.logQuadraticTwice x
  rw [hv', he', M.directed_sum_eq R.simple, M.logQuadraticTwice_split]

theorem MatrixRealization.framing_eq {g : Graph} {k : ℤ} {M : Intersection ι}
    (R : MatrixRealization g k M) : framingSum g k = M.matrixFramingSum := by
  have hv := (R.vertices.map framingEval).sum_eq
  simp only [List.map_cons, List.sum_cons, List.map_map] at hv
  rw [Finset.sum_map_toList] at hv
  simpa [framingSum, Intersection.matrixFramingSum, framingEval, Function.comp_def] using hv

/-- Section 4 in the finite-matrix language used by the rest of the project. -/
theorem abc_matrix_bound {kind : Kind} {g : Graph} {m : ℕ} {M : Intersection ι}
    (built : Built kind g m) (R : MatrixRealization g kind.finalWeight M) (x : ICycle ι) :
    M.logQuadraticTwice x ≤ 2 * (m : ℤ) := by
  rw [← R.quadratic_eq x]
  exact abc_quadratic_bound built (R.liftCycle x)

theorem abc_matrix_framing {kind : Kind} {g : Graph} {m : ℕ} {M : Intersection ι}
    (built : Built kind g m) (R : MatrixRealization g kind.finalWeight M) :
    M.matrixFramingSum = 1 - (m : ℤ) := by
  rw [← R.framing_eq]
  exact abc_framing_identity built

theorem abc_matrix_technical {kind : Kind} {g : Graph} {m : ℕ} {M : Intersection ι}
    (built : Built kind g m) (R : MatrixRealization g kind.finalWeight M)
    (w : ICycle ι) (hS hL : ℤ) (hLformula : 2*hL = M.logQuadraticTwice w)
    (strictComparison : hS+1 ≤ hL) : hS + M.matrixFramingSum ≤ 0 := by
  have hb := abc_matrix_bound built R w
  have hf := abc_matrix_framing built R
  omega

end QHD.Lattice

#print axioms QHD.Numerical.Intersection.logQuadraticTwice_split
#print axioms QHD.Lattice.MatrixRealization.quadratic_eq
#print axioms QHD.Lattice.abc_matrix_bound
#print axioms QHD.Lattice.abc_matrix_technical
