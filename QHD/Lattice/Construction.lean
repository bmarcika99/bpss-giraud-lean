import QHD.Lattice.Arithmetic

/-! A construction-certificate representation of the ABC graph families.
The active vertex has framing -1 until the final modification. An edge is
stored once, with arbitrary orientation. Lists and permutation witnesses
avoid index transports as a new vertex is added. Distinctness and the tree
invariant are intended to be verified separately; the quadratic estimate
actually holds for this more general syntactic construction relation. -/

namespace QHD.Lattice

abbrev Vertex := ℕ
abbrev Cycle := Vertex → ℤ
abbrev WeightedVertex := Vertex × ℤ
abbrev Edge := Vertex × Vertex

structure Graph where
  active : Vertex
  passive : List WeightedVertex
  edges : List Edge
  deriving Repr

def Graph.vertexNames (g : Graph) : List Vertex :=
  g.active :: g.passive.map Prod.fst

def vertexEval (D : Cycle) (p : WeightedVertex) : ℤ := vertexTerm p.2 (D p.1)
def edgeEval (D : Cycle) (e : Edge) : ℤ := edgeTerm (D e.1) (D e.2)
def framingEval (p : WeightedVertex) : ℤ := p.2 - 3

/-- q2 of the actual list of vertices and edges, with active weight -k. -/
def q2 (g : Graph) (k : ℤ) (D : Cycle) : ℤ :=
  vertexTerm k (D g.active) + (g.passive.map (vertexEval D)).sum +
    (g.edges.map (edgeEval D)).sum

def framingSum (g : Graph) (k : ℤ) : ℤ :=
  k - 3 + (g.passive.map framingEval).sum

def initial : Kind → Graph
  | .A => ⟨0, [(1,3),(2,3),(3,3)], [(0,1),(0,2),(0,3)]⟩
  | .B => ⟨0, [(1,4),(2,4),(3,2)], [(0,1),(0,2),(0,3)]⟩
  | .C => ⟨0, [(1,6),(2,3),(3,2)], [(0,1),(0,2),(0,3)]⟩

def blowupOne (g : Graph) (r : Vertex) : Graph :=
  ⟨r, (g.active,2)::g.passive, (g.active,r)::g.edges⟩

/-- Orientation of the old edge is irrelevant to its contribution. -/
def oldEdge (g : Graph) (v : Vertex) (rev : Bool) : Edge :=
  if rev then (v,g.active) else (g.active,v)

def blowupTwo (g : Graph) (r v : Vertex) (d : ℤ)
    (vs : List WeightedVertex) (es : List Edge) : Graph :=
  ⟨r, (g.active,2)::(v,d+1)::vs, (g.active,r)::(r,v)::es⟩

/-- Cost records the number of B-1 operations. The permutation witnesses
say precisely which passive vertex and incident edge are being removed. -/
inductive Step : Graph → Graph → ℕ → Prop where
  | one (g : Graph) (r : Vertex) (fresh : r ∉ g.vertexNames) :
      Step g (blowupOne g r) 1
  | two (g : Graph) (r v : Vertex) (d : ℤ)
      (vs : List WeightedVertex) (es : List Edge) (rev : Bool)
      (fresh : r ∉ g.vertexNames)
      (hv : g.passive.Perm ((v,d)::vs))
      (he : g.edges.Perm (oldEdge g v rev :: es)) :
      Step g (blowupTwo g r v d vs es) 0

inductive Built (k : Kind) : Graph → ℕ → Prop where
  | base : Built k (initial k) 0
  | next {g h : Graph} {m c : ℕ} :
      Built k g m → Step g h c → Built k h (m+c)

theorem q2_initial_eq (k : Kind) (D : Cycle) :
    q2 (initial k) 1 D = initialPolynomial k (D 0) (D 1) (D 2) (D 3) := by
  cases k <;> simp [initial, q2, vertexEval, edgeEval, vertexTerm, edgeTerm,
    initialPolynomial] <;> ring

theorem q2_b1_delta (g : Graph) (r : Vertex) (D : Cycle) :
    q2 (blowupOne g r) 1 D - q2 g 1 D =
      -(D r-D g.active)*(D r-D g.active+3) := by
  simp [q2, blowupOne, vertexEval, edgeEval, vertexTerm, edgeTerm] <;> ring

theorem q2_b2_delta (g : Graph) (r v : Vertex) (d : ℤ)
    (vs : List WeightedVertex) (es : List Edge) (rev : Bool)
    (hv : g.passive.Perm ((v,d)::vs))
    (he : g.edges.Perm (oldEdge g v rev :: es)) (D : Cycle) :
    q2 (blowupTwo g r v d vs es) 1 D - q2 g 1 D =
      -(D r-D g.active-D v)*(D r-D g.active-D v+1) := by
  have hV : (g.passive.map (vertexEval D)).sum =
      (((v,d)::vs).map (vertexEval D)).sum := (hv.map (vertexEval D)).sum_eq
  have hE : (g.edges.map (edgeEval D)).sum =
      ((oldEdge g v rev :: es).map (edgeEval D)).sum := (he.map (edgeEval D)).sum_eq
  unfold q2
  rw [hV, hE]
  cases rev <;>
    simp [blowupTwo, oldEdge, vertexEval, edgeEval, vertexTerm, edgeTerm] <;>
    ring

theorem q2_step_le {g h : Graph} {c : ℕ} (s : Step g h c) (D : Cycle) :
    q2 h 1 D ≤ q2 g 1 D + 2*(c : ℤ) := by
  have hOne (g₀ : Graph) (r : Vertex) :
      q2 (blowupOne g₀ r) 1 D ≤ q2 g₀ 1 D + 2*((1 : ℕ) : ℤ) := by
    have hd := q2_b1_delta g₀ r D
    have hu := b1_increment_le (D r-D g₀.active)
    omega
  have hTwo (g₀ : Graph) (r v : Vertex) (d : ℤ)
      (vs : List WeightedVertex) (es : List Edge) (rev : Bool)
      (hv : g₀.passive.Perm ((v,d)::vs))
      (he : g₀.edges.Perm (oldEdge g₀ v rev :: es)) :
      q2 (blowupTwo g₀ r v d vs es) 1 D ≤
        q2 g₀ 1 D + 2*((0 : ℕ) : ℤ) := by
    have hd := q2_b2_delta g₀ r v d vs es rev hv he D
    have hu := b2_increment_le (D r-D g₀.active-D v)
    omega
  cases s with
  | one r fresh => exact hOne _ r
  | two r v d vs es rev fresh hv he => exact hTwo _ r v d vs es rev hv he

theorem q2_built_le {k : Kind} {g : Graph} {m : ℕ}
    (h : Built k g m) (D : Cycle) : q2 g 1 D ≤ 2*(m : ℤ) := by
  induction h with
  | base =>
    rw [q2_initial_eq]
    simpa using initialPolynomial_le k (D 0) (D 1) (D 2) (D 3)
  | next h s ih =>
    have hs := q2_step_le s D
    omega

theorem q2_modification_delta (g : Graph) (k : ℤ) (D : Cycle) :
    q2 g k D - q2 g 1 D = -(k-1)*(D g.active)*(D g.active-1) := by
  unfold q2 vertexTerm
  ring

/-- The universal lattice bound in Section 4, with both sides multiplied
by two. No definiteness, rationality or analytic hypothesis is required. -/
theorem abc_quadratic_bound {k : Kind} {g : Graph} {m : ℕ}
    (h : Built k g m) (D : Cycle) : q2 g k.finalWeight D ≤ 2*(m : ℤ) := by
  have h₁ := q2_built_le h D
  have h₂ := q2_modification_delta g k.finalWeight D
  have h₃ := modification_increment_le k.finalWeight (D g.active) k.finalWeight_ge
  omega

theorem framing_initial (k : Kind) :
    framingSum (initial k) 1 = 2 - k.finalWeight := by
  cases k <;> norm_num [framingSum, initial, framingEval, Kind.finalWeight]

theorem framing_step {g h : Graph} {c : ℕ} (s : Step g h c) :
    framingSum h 1 = framingSum g 1 - (c : ℤ) := by
  have hOne (g₀ : Graph) (r : Vertex) :
      framingSum (blowupOne g₀ r) 1 = framingSum g₀ 1 - ((1 : ℕ) : ℤ) := by
    simp [framingSum, blowupOne, framingEval] <;> ring
  have hTwo (g₀ : Graph) (r v : Vertex) (d : ℤ)
      (vs : List WeightedVertex) (es : List Edge)
      (hv : g₀.passive.Perm ((v,d)::vs)) :
      framingSum (blowupTwo g₀ r v d vs es) 1 =
        framingSum g₀ 1 - ((0 : ℕ) : ℤ) := by
    have hV : (g₀.passive.map framingEval).sum =
        (((v,d)::vs).map framingEval).sum := (hv.map framingEval).sum_eq
    unfold framingSum
    rw [hV]
    simp [blowupTwo, framingEval] <;> ring
  cases s with
  | one r fresh => exact hOne _ r
  | two r v d vs es rev fresh hv he => exact hTwo _ r v d vs es hv

theorem framing_built {k : Kind} {g : Graph} {m : ℕ}
    (h : Built k g m) : framingSum g 1 = 2-k.finalWeight-(m : ℤ) := by
  induction h with
  | base => simpa using framing_initial k
  | next h s ih =>
    have hs := framing_step s
    omega

/-- Equation (4.2) in the earlier numbering, after the modification. -/
theorem abc_framing_identity {k : Kind} {g : Graph} {m : ℕ}
    (h : Built k g m) : framingSum g k.finalWeight = 1-(m : ℤ) := by
  have h₁ := framing_built h
  have h₂ : framingSum g k.finalWeight = framingSum g 1 + k.finalWeight-1 := by
    unfold framingSum
    ring
  omega

#print axioms abc_quadratic_bound
#print axioms abc_framing_identity

end QHD.Lattice
