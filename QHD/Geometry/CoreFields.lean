import QHD.Numerical.ConnectedPeeling

/-! Initial restriction without a leaf count. On the non-end core let
a i j be the normal Euler coefficient on i at the intersection with j.
The other coefficient there is a j i. On a two-valent component the
normal coordinate change is v = z^d u and w = 1/z. Thus the outgoing
pair is (a + d b, -b). We prove that these local matching rules force
vanishing on a connected core containing two distinct nodes. -/

namespace QHD.Geometry
open QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

def TwoNodes (M : Intersection ι) : Prop :=
  ∃ x y, x ≠ y ∧ 3 ≤ M.valency x ∧ 3 ≤ M.valency y

def CoreEdge (M : Intersection ι) (i j : ι) : Prop :=
  0 < M.innerCycle i ∧ 0 < M.innerCycle j ∧ M.Adjacent i j

theorem CoreEdge.symm {M : Intersection ι} {i j : ι} (h : CoreEdge M i j) :
    CoreEdge M j i := ⟨h.2.1,h.1,M.adjacent_symm h.2.2⟩

structure CoreMatching (M : Intersection ι) (a : ι → ι → K) : Prop where
  node : ∀ i j, CoreEdge M i j → 3 ≤ M.valency i → a j i = 0
  nodeConstant : ∀ i j k, CoreEdge M i j → CoreEdge M i k →
    3 ≤ M.valency i → a i j = a i k
  transfer : ∀ i j k, CoreEdge M i j → CoreEdge M i k → j ≠ k →
    M.valency i = 2 →
    a i k = a i j + ((-M.entry i i : ℤ) : K) * a j i ∧ a k i = -a j i

namespace CoreMatching

variable {M : Intersection ι} {a : ι → ι → K}

private theorem degree {i j : ι} (h : CoreEdge M i j) : 2 ≤ M.valency i := by
  by_contra hn
  have hp := h.1
  simp [Intersection.innerCycle, hn] at hp

private theorem spreads (t : CoreMatching M a) {i j k : ι}
    (h : CoreEdge M i j) (g : CoreEdge M i k) (p : a i j = 0) (q : a j i = 0) :
    a i k = 0 ∧ a k i = 0 := by
  by_cases he : j = k
  · subst k
    exact ⟨p,q⟩
  by_cases hn : 3 ≤ M.valency i
  · exact ⟨(t.nodeConstant i j k h g hn).symm.trans p,t.node i k g hn⟩
  have hd := degree h
  obtain ⟨u,v⟩ := t.transfer i j k h g he (by omega)
  rw [u,v,p,q,mul_zero,add_zero,neg_zero]
  exact ⟨rfl,rfl⟩

private theorem all_of_pair (t : CoreMatching M a) (hc : M.CutConnected)
    {i j : ι} (h : CoreEdge M i j) (p : a i j = 0) (q : a j i = 0) :
    ∀ x y, CoreEdge M x y → a x y = 0 := by
  classical
  let Z := fun x => ∀ y, CoreEdge M x y → a x y = 0 ∧ a y x = 0
  let s := Finset.univ.filter Z
  have hs : ∀ x, x ∈ s ↔ Z x := fun x => by simp [s]
  have hi : i ∈ s := (hs i).mpr (fun _ g => spreads t h g p q)
  intro x y g
  by_cases hx : x ∈ s
  · exact ((hs x).mp hx y g).1
  obtain ⟨u,hu,v,hv,up,vp,huv⟩ := M.connectedSupport_of_inner hc le_rfl s
    ⟨i,hi,h.1⟩ ⟨x,hx,g.1⟩
  have e : CoreEdge M u v := ⟨up,vp,huv⟩
  obtain ⟨l,r⟩ := (hs u).mp hu v e
  exact False.elim (hv ((hs v).mpr fun _ f => spreads t e.symm f r l))

/-- Keep the preceding vertex, so an extension cannot turn back. -/
private inductive WalkFrom (M : Intersection ι) (x : ι) : ι → ι → Prop where
  | start {j} : CoreEdge M x j → WalkFrom M x x j
  | next {i j k} : WalkFrom M x i j → CoreEdge M j k → i ≠ k → WalkFrom M x j k

private theorem walk_edge {x i j : ι} (h : WalkFrom M x i j) : CoreEdge M i j := by
  cases h with
  | start h => exact h
  | next _ h _ => exact h

private theorem reaches (hc : M.CutConnected) {x y : ι}
    (hx : 0 < M.innerCycle x) (hy : 0 < M.innerCycle y) (hne : x ≠ y) :
    ∃ i, WalkFrom M x i y := by
  classical
  let s := Finset.univ.filter (fun j => j = x ∨ ∃ i, WalkFrom M x i j)
  have hs : ∀ j, j ∈ s ↔ j = x ∨ ∃ i, WalkFrom M x i j := fun j => by simp [s]
  by_contra h
  have hx' : x ∈ s := (hs x).mpr (.inl rfl)
  have hy' : y ∉ s := fun m => ((hs y).mp m).elim (Ne.symm hne) h
  obtain ⟨u,hu,v,hv,up,vp,huv⟩ := M.connectedSupport_of_inner hc le_rfl s
    ⟨x,hx',hx⟩ ⟨y,hy',hy⟩
  have e : CoreEdge M u v := ⟨up,vp,huv⟩
  apply hv
  apply (hs v).mpr
  rcases (hs u).mp hu with rfl | ⟨j,w⟩
  · exact .inr ⟨_,.start e⟩
  by_cases hj : j = v
  · subst v
    cases w with
    | start => exact .inl rfl
    | next w _ _ => exact .inr ⟨_,w⟩
  · exact .inr ⟨_,.next w e hj⟩

/-! The characteristic-independent version records the two continuants
of a walk between nodes. Only the final continuant is required to remain
nonzero in the coefficient field. Intermediate continuants may vanish. -/

/-- A nonbacktracking walk whose interior vertices have valency two.
The two integer labels are successive continuants of the chain. -/
inductive CoreChain (M : Intersection ι) (x : ι) : ι → ι → ℤ → ℤ → Prop where
  | start {j} : CoreEdge M x j → CoreChain M x x j 0 1
  | next {i j k p q} : CoreChain M x i j p q → CoreEdge M j k →
      i ≠ k → M.valency j = 2 → CoreChain M x j k q (-M.entry j j * q - p)

theorem CoreChain.edge {x i j p q} (w : CoreChain M x i j p q) : CoreEdge M i j := by
  cases w with
  | start e => exact e
  | next _ e _ _ => exact e

theorem CoreChain.positive {x i j p q} (w : CoreChain M x i j p q)
    (hd : ∀ i, M.entry i i ≤ -2) : 0 ≤ p ∧ p < q := by
  induction w with
  | start e => exact ⟨le_rfl, by norm_num⟩
  | @next i j k p q w e ne hj ih =>
    have hq : 0 ≤ q := by omega
    have hh := mul_le_mul_of_nonneg_right (show 2 ≤ -M.entry j j by
      have := hd j
      omega) hq
    exact ⟨hq, by omega⟩

private theorem chain_or_node {x i j} (w : WalkFrom M x i j) :
    (∃ i' j' p q, CoreChain M x i' j' p q ∧ 3 ≤ M.valency j') ∨
    (∃ p q, CoreChain M x i j p q) := by
  induction w with
  | start e => exact Or.inr ⟨0,1,.start e⟩
  | @next i j k w e ne ih =>
    rcases ih with h | ⟨p,q,c⟩
    · exact Or.inl h
    · by_cases hn : 3 ≤ M.valency j
      · exact Or.inl ⟨i,j,p,q,c,hn⟩
      · have hj := degree c.edge.symm
        exact Or.inr ⟨q,_,.next c e ne (by omega)⟩

/-- Existence of an integer continuant certificate uses only the graph.
Stop the walk at its first node after the starting node. -/
theorem exists_core_chain (M : Intersection ι) (hc : M.CutConnected)
    (hd : ∀ i, M.entry i i ≤ -2) (hn : TwoNodes M) :
    ∃ x i y p q, CoreChain M x i y p q ∧
      3 ≤ M.valency x ∧ 3 ≤ M.valency y ∧ 0 < q := by
  obtain ⟨x,y,hne,hx,hy⟩ := hn
  have px : 0 < M.innerCycle x := by simp [Intersection.innerCycle, show 2 ≤ M.valency x by omega]
  have py : 0 < M.innerCycle y := by simp [Intersection.innerCycle, show 2 ≤ M.valency y by omega]
  obtain ⟨i,w⟩ := reaches hc px py hne
  rcases chain_or_node w with ⟨i',j',p,q,c,hj⟩ | ⟨p,q,c⟩
  · have hh := c.positive hd
    exact ⟨x,i',j',p,q,c,hx,hj,by omega⟩
  · have hh := c.positive hd
    exact ⟨x,i,y,p,q,c,hx,hy,by omega⟩

/-- Propagate the matching coefficients without dividing by any
intermediate continuant. -/
theorem CoreChain.coefficients (t : CoreMatching M a) (hc : M.CutConnected)
    {x i j p q} (w : CoreChain M x i j p q) (hx : 3 ≤ M.valency x) :
    ∃ c : K, (c = 0 → ∀ u v, CoreEdge M u v → a u v = 0) ∧
      a j i = -(p : K) * c ∧ a i j = (q : K) * c := by
  induction w with
  | @start j e =>
    have h := t.node x j e hx
    exact ⟨a x j, fun hz => all_of_pair t hc e hz h, by simp [h], by simp⟩
  | @next i j k p q w e ne hj ih =>
    obtain ⟨c,hc',hu,hv⟩ := ih
    obtain ⟨h₁,h₂⟩ := t.transfer j i k w.edge.symm e ne hj
    refine ⟨c,hc',?_,?_⟩
    · rw [h₂,hv,neg_mul]
    · rw [h₁,hu,hv]
      push_cast
      ring

/-- The initial core vanishing over any field in which the chosen
connecting-chain continuant is nonzero. -/
theorem CoreChain.vanish (t : CoreMatching M a) (hc : M.CutConnected)
    {x i y p q} (w : CoreChain M x i y p q)
    (hx : 3 ≤ M.valency x) (hy : 3 ≤ M.valency y) (hq : (q : K) ≠ 0) :
    ∀ u v, CoreEdge M u v → a u v = 0 := by
  obtain ⟨c,hc',_,he⟩ := CoreChain.coefficients t hc w hx
  have hz := t.node y i w.edge.symm hy
  rw [he] at hz
  exact hc' ((mul_eq_zero.mp hz).resolve_left hq)

/-- The positive integers p < q are carried in ℤ. No ordering of K is used. -/
private theorem propagation [CharZero K] (t : CoreMatching M a)
    (hd : ∀ i, M.entry i i ≤ -2) {x : ι} (hx : 3 ≤ M.valency x)
    (nz : ∀ i j, CoreEdge M i j → a i j = 0 → a j i ≠ 0)
    {i j : ι} (w : WalkFrom M x i j) :
    a i j ≠ 0 ∧ ∃ (p q : ℤ) (c : K), 0 ≤ p ∧ p < q ∧ c ≠ 0 ∧
      a j i = -(p : K) * c ∧ a i j = (q : K) * c := by
  induction w with
  | @start j e =>
    have h := t.node x j e hx
    have hc := nz j x e.symm h
    exact ⟨hc,0,1,a x j,le_rfl,by norm_num,hc,by simp [h],by simp⟩
  | @next i j k w e ne ih =>
    obtain ⟨ha,p,q,c,hp,hq,hc,hu,hv⟩ := ih
    have g := (walk_edge w).symm
    have hn : ¬ 3 ≤ M.valency j := fun h => ha (t.node j i g h)
    have hj := degree g
    obtain ⟨h₁,h₂⟩ := t.transfer j i k g e ne (by omega)
    have hq0 : 0 ≤ q := by omega
    have hlt : q < -M.entry j j * q - p := by
      have hh := mul_le_mul_of_nonneg_right (show 2 ≤ -M.entry j j by
        have := hd j
        omega) hq0
      omega
    have he : a j k = ((-M.entry j j * q - p : ℤ) : K) * c := by
      rw [h₁,hu,hv]
      push_cast
      ring
    have hne : a j k ≠ 0 := by
      rw [he]
      apply mul_ne_zero _ hc
      exact_mod_cast (ne_of_gt (hq0.trans_lt hlt))
    exact ⟨hne,q,_,c,hq0,hlt,hc,by rw [h₂,hv,neg_mul],he⟩

theorem vanish [CharZero K] (t : CoreMatching M a) (hc : M.CutConnected)
    (hd : ∀ i, M.entry i i ≤ -2) (hn : TwoNodes M) :
    ∀ u v, CoreEdge M u v → a u v = 0 := by
  obtain ⟨x,y,hne,hx,hy⟩ := hn
  have px : 0 < M.innerCycle x := by simp [Intersection.innerCycle, show 2 ≤ M.valency x by omega]
  have py : 0 < M.innerCycle y := by simp [Intersection.innerCycle, show 2 ≤ M.valency y by omega]
  by_contra h
  have nz : ∀ i j, CoreEdge M i j → a i j = 0 → a j i ≠ 0 :=
    fun _ _ e l r => h (all_of_pair t hc e l r)
  obtain ⟨i,w⟩ := reaches hc px py hne
  exact (propagation t hd hx nz w).1 (t.node _ _ (walk_edge w).symm hy)

end CoreMatching
end QHD.Geometry

#print axioms QHD.Geometry.CoreMatching.vanish
