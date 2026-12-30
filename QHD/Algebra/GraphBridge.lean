import QHD.Algebra.ForestGauge
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Bridges from Mathlib's graph theory to the matrix/cut/leaf interfaces.
The hereditary leaf condition is proved by choosing a longest path whose
support lies in a given nonempty finite subset. A neighbor of its initial
vertex either extends the path (contradiction) or lies in the support.
Acyclicity then implies the prefix to this neighbor is the single edge.
This uses the Mathlib v4.19 path API, not later connected-component lemmas. -/

namespace QHD.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every finite acyclic simple graph has the hereditary leaf property. -/
theorem leafPeelable_of_acyclic (G : SimpleGraph ι) (hG : G.IsAcyclic) :
    LeafPeelable G.Adj := by
  classical
  intro s hs
  obtain ⟨v,hv⟩ := hs
  let P : ℕ → Prop := fun n =>
    ∃ (a b : ι) (p : G.Walk a b), p.IsPath ∧
      (∀ j ∈ p.support, j ∈ s) ∧ p.length = n
  let L : Finset ℕ := (Finset.range (Fintype.card ι)).filter P
  have hL : ∀ n, n ∈ L ↔ P n := by
    intro n
    constructor
    · intro hn
      exact (Finset.mem_filter.mp hn).2
    · rintro ⟨a,b,p,hp,hsupp,rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hp.length_lt, ⟨a,b,p,hp,hsupp,rfl⟩⟩
  have hzero : P 0 := by
    refine ⟨v,v,SimpleGraph.Walk.nil,SimpleGraph.Walk.IsPath.nil,?_,rfl⟩
    intro j hj
    have he : j = v := by simpa using hj
    simpa [he] using hv
  have hLne : L.Nonempty := ⟨0,(hL 0).mpr hzero⟩
  obtain ⟨n,hn,hmax⟩ := Finset.exists_max_image L id hLne
  obtain ⟨u,w,p,hp,hsupp,hlen⟩ := (hL n).mp hn
  have hneighbor : ∀ j ∈ s, G.Adj u j → j = p.snd := by
    intro j hj huj
    have hm : j ∈ p.support := by
      by_contra hnot
      let q : G.Walk j w := SimpleGraph.Walk.cons (huj.symm) p
      have hq : q.IsPath := hp.cons hnot
      have hqs : ∀ a ∈ q.support, a ∈ s := by
        intro a ha
        change a ∈ j :: p.support at ha
        rcases List.mem_cons.mp ha with he | ha'
        · simpa [he] using hj
        · exact hsupp a ha'
      have hqL : q.length ∈ L := (hL _).mpr ⟨j,w,q,hq,hqs,rfl⟩
      have hle : q.length ≤ n := hmax q.length hqL
      change p.length + 1 ≤ n at hle
      omega
    have hne : j ≠ u := by
      intro he
      subst j
      exact G.irrefl huj
    have he : (⟨p.takeUntil j hm,hp.takeUntil hm⟩ : G.Path u j) =
        ⟨huj.toWalk,SimpleGraph.Walk.IsPath.of_adj huj⟩ := hG.path_unique _ _
    have he' : p.takeUntil j hm = huj.toWalk := congrArg Subtype.val he
    have hh := SimpleGraph.Walk.snd_takeUntil hne p hm
    rw [he'] at hh
    change j = p.snd at hh
    exact hh
  refine ⟨u,hsupp u p.start_mem_support,?_⟩
  intro j hj l hl huj hul
  exact (hneighbor j hj huj).trans (hneighbor l hl hul).symm

end QHD.Algebra

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Forget the weights and keep the positive off-diagonal entries. -/
def supportGraph (M : Intersection ι) : SimpleGraph ι where
  Adj := M.Adjacent
  symm := by
    constructor
    intro i j h
    exact M.adjacent_symm h
  loopless := by
    constructor
    intro i h
    exact h.1 rfl

/-- A set closed under adjacency contains the endpoint of every walk
whose initial point it contains. -/
theorem walk_mem_of_closed (M : Intersection ι) (s : Finset ι)
    (hc : ∀ i ∈ s, ∀ j, M.Adjacent i j → j ∈ s)
    {a b : ι} (w : M.supportGraph.Walk a b) : a ∈ s → b ∈ s := by
  induction w with
  | nil => exact id
  | cons h w ih =>
    intro ha
    exact ih (hc _ ha _ h)

/-- Ordinary graph connectedness implies the cut property used in the
Giraud and anticanonical-cycle arguments. -/
theorem cutConnected_of_connected (M : Intersection ι)
    (hconn : M.supportGraph.Connected) : M.CutConnected := by
  classical
  intro s hs hproper
  by_contra hcut
  have hclosed : ∀ i ∈ s, ∀ j, M.Adjacent i j → j ∈ s := by
    intro i hi j hij
    by_contra hj
    exact hcut ⟨i,hi,j,hj,hij.2⟩
  obtain ⟨a,ha⟩ := hs
  apply hproper
  ext b
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨w⟩ := hconn.preconnected a b
  exact M.walk_mem_of_closed s hclosed w ha

/-- Acyclicity discharges the forest hypothesis in the polynomial proof. -/
theorem leafPeelable_of_support_acyclic (M : Intersection ι)
    (h : M.supportGraph.IsAcyclic) : QHD.Algebra.LeafPeelable M.Adjacent :=
  QHD.Algebra.leafPeelable_of_acyclic M.supportGraph h

end QHD.Numerical.Intersection

#print axioms QHD.Algebra.leafPeelable_of_acyclic
#print axioms QHD.Numerical.Intersection.cutConnected_of_connected
