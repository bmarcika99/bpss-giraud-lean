import QHD.Numerical.ResolutionWeights
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-! The diagonal gauge in the zero-residue tangential vanishing lemma.
A rooted forest is represented by a height function, with distinct
heights across edges and at most one neighbor of lower height. These
properties imply the leaf-peeling property for every induced subgraph.
The bridge from a Mathlib acyclic SimpleGraph to these rooted-forest
certificates is not yet included. -/

namespace QHD.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K]

/-- The hereditary leaf property of a forest. -/
def LeafPeelable (adj : ι → ι → Prop) : Prop :=
  ∀ s : Finset ι, s.Nonempty → ∃ i ∈ s,
    ∀ j ∈ s, ∀ l ∈ s, adj i j → adj i l → j = l

theorem leafPeelable_of_height (adj : ι → ι → Prop) (height : ι → ℕ)
    (hne : ∀ i j, adj i j → height i ≠ height j)
    (parent : ∀ i j l, adj i j → adj i l → height j < height i → height l < height i → j = l) :
    LeafPeelable adj := by
  intro s hs
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s height hs
  refine ⟨i,hi,?_⟩
  intro j hj l hl hij hil
  exact parent i j l hij hil (lt_of_le_of_ne (hmax j hj) (Ne.symm (hne i j hij)))
    (lt_of_le_of_ne (hmax l hl) (Ne.symm (hne i l hil)))

/-- The desired diagonal conjugating factors on a subset. -/
def HasGauge (adj : ι → ι → Prop) (lam : ι → ι → K) (s : Finset ι) : Prop :=
  ∃ c : ι → K, (∀ i ∈ s, c i ≠ 0) ∧
    ∀ i ∈ s, ∀ j ∈ s, adj i j → lam i j * c j = c i

/-- Extend a gauge over one vertex having at most one old neighbor. -/
theorem gauge_insert (adj : ι → ι → Prop) (lam : ι → ι → K)
    (sym : ∀ i j, adj i j → adj j i) (irr : ∀ i, ¬ adj i i)
    (recip : ∀ i j, adj i j → lam i j * lam j i = 1)
    {s : Finset ι} {i : ι} (hi : i ∉ s)
    (leaf : ∀ j ∈ s, ∀ l ∈ s, adj i j → adj i l → j = l)
    (old : HasGauge adj lam s) : HasGauge adj lam (insert i s) := by
  classical
  obtain ⟨c,hc,hmatch⟩ := old
  have hnew : ∃ a : K, a ≠ 0 ∧ ∀ j ∈ s, adj i j → lam i j * c j = a := by
    by_cases h : ∃ j ∈ s, adj i j
    · obtain ⟨p,hp,hip⟩ := h
      have hl : lam i p ≠ 0 := by
        intro he
        have hh := recip i p hip
        rw [he,zero_mul] at hh
        exact zero_ne_one hh
      refine ⟨lam i p * c p, mul_ne_zero hl (hc p hp), ?_⟩
      intro j hj hij
      rw [leaf j hj p hp hij hip]
    · exact ⟨1,one_ne_zero,fun j hj hij => False.elim (h ⟨j,hj,hij⟩)⟩
  obtain ⟨a,ha,hamatch⟩ := hnew
  let d : ι → K := fun j => if j = i then a else c j
  refine ⟨d, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with he | hj'
    · subst j
      simpa [d] using ha
    · have hne : j ≠ i := by intro h; subst j; exact hi hj'
      simpa [d,hne] using hc j hj'
  · intro j hj l hl hjl
    rcases Finset.mem_insert.mp hj with hj' | hj'
    · subst j
      rcases Finset.mem_insert.mp hl with hl' | hl'
      · subst l
        exact False.elim (irr i hjl)
      · have hne : l ≠ i := by intro h; subst l; exact hi hl'
        simpa [d,hne] using hamatch l hl' hjl
    · have hne : j ≠ i := by intro h; subst j; exact hi hj'
      rcases Finset.mem_insert.mp hl with hl' | hl'
      · subst l
        have hji := hamatch j hj' (sym j i hjl)
        have hr := recip j i hjl
        have hh : lam j i * a = c j := by
          rw [← hji, ← mul_assoc, hr, one_mul]
        simpa [d,hne] using hh
      · have hne' : l ≠ i := by intro h; subst l; exact hi hl'
        simpa [d,hne,hne'] using hmatch j hj' l hl' hjl

/-- A gauge on every finite induced subforest, by leaf elimination. -/
theorem forest_gauge (adj : ι → ι → Prop) (lam : ι → ι → K)
    (sym : ∀ i j, adj i j → adj j i) (irr : ∀ i, ¬ adj i i)
    (recip : ∀ i j, adj i j → lam i j * lam j i = 1)
    (forest : LeafPeelable adj) (s : Finset ι) : HasGauge adj lam s := by
  classical
  have aux : ∀ n : ℕ, ∀ t : Finset ι, t.card ≤ n → HasGauge adj lam t := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have hzero : t.card = 0 := by omega
      have he := Finset.card_eq_zero.mp hzero
      subst t
      exact ⟨fun _ => 1, by simp, by simp⟩
    | succ n ih =>
      intro t ht
      by_cases he : t = ∅
      · subst t
        exact ⟨fun _ => 1, by simp, by simp⟩
      · have hne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
        obtain ⟨i,hi,hleaf⟩ := forest t hne
        have hcard : (t.erase i).card ≤ n := by
          rw [Finset.card_erase_of_mem hi]
          omega
        have hg := ih (t.erase i) hcard
        have h := gauge_insert adj lam sym irr recip (s := t.erase i) (i := i)
          (by simp) (fun j hj l hl => hleaf j (Finset.mem_of_mem_erase hj) l (Finset.mem_of_mem_erase hl)) hg
        rwa [Finset.insert_erase hi] at h
  exact aux s.card s le_rfl

/-- The theorem in the form needed for the full vertex set. -/
theorem forest_gauge_all (adj : ι → ι → Prop) (lam : ι → ι → K)
    (sym : ∀ i j, adj i j → adj j i) (irr : ∀ i, ¬ adj i i)
    (recip : ∀ i j, adj i j → lam i j * lam j i = 1)
    (forest : LeafPeelable adj) :
    ∃ c : ι → K, (∀ i, c i ≠ 0) ∧ ∀ i j, adj i j → lam i j * c j = c i := by
  obtain ⟨c,hc,hm⟩ := forest_gauge adj lam sym irr recip forest Finset.univ
  exact ⟨c,fun i => hc i (Finset.mem_univ _),fun i j => hm i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

end QHD.Algebra

#print axioms QHD.Algebra.leafPeelable_of_height
#print axioms QHD.Algebra.forest_gauge
