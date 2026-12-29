import QHD.Algebra.ForestLifting

/-! # Simultaneous generators on an affine exceptional forest

The only incidence input is that non-neighbours are disjoint and that
at a neighbouring pair every scalar on their common quotient comes from K.
The latter also allows an empty intersection on a chart. No reducedness,
transversality or principality assumption on the ambient ring is used.
-/

namespace QHD.Algebra

set_option maxHeartbeats 1000000

universe u v w z

variable {ι : Type v} [DecidableEq ι] [Fintype ι]
    {K : Type z} [Field K] {R : Type u} [CommRing R]
    {T : Type w} [AddCommGroup T] [Module R T]
    {N : ι → Type w} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    {adj : ι → ι → Prop} (σ : K →+* R) (I : ι → Ideal R)
    (p : ∀ i, T →ₗ[R] N i)

/-- An empty intersection is permitted even for a graph edge. -/
structure ScalarIntersections : Prop where
  nonedge : ∀ i j, i ≠ j → ¬ adj i j → I i ⊔ I j = ⊤
  edge : ∀ i j, adj i j → ∀ r : R, ∃ c : K, r - σ c ∈ I i ⊔ I j

variable {σ I p}

private def CyclicAt (i : ι) (x : T) : Prop :=
  ∀ t : T, ∃ r : R, p i t = r • p i x

private theorem separated (h : ScalarIntersections (adj := adj) σ I)
    (kill : ∀ i r, r ∈ I i → ∀ x : T, p i (r • x) = 0) :
    SeparatedAway p adj := by
  intro i j ne nonedge
  have h1 : (1 : R) ∈ I i ⊔ I j := by rw [h.nonedge i j ne nonedge]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  refine ⟨b, ?_, kill j b hb⟩
  intro x
  have e := congrArg (fun r : R => p i (r • x)) hab
  rw [add_smul, map_add, kill i a ha x, zero_add, one_smul] at e
  exact e

/-- Rescale the generator on a new leaf by a nonzero constant so that it
agrees with the old generator at their possible common point. -/
private theorem match_pair (h : ScalarIntersections (adj := adj) σ I)
    (kill : ∀ i r, r ∈ I i → ∀ x : T, p i (r • x) = 0)
    {i j : ι} (e : adj i j) {x y : T}
    (hx : CyclicAt (p := p) i x) (hy : CyclicAt (p := p) j y) :
    ∃ c : K, c ≠ 0 ∧ ∃ w : T, p i w = σ c • p i x ∧ p j w = p j y := by
  obtain ⟨r, hr⟩ := hx y
  obtain ⟨c, hc⟩ := h.edge i j e r
  let S := LinearMap.ker (p i) ⊔ LinearMap.ker (p j)
  have h₁ : y - r • x ∈ S := by
    have hleft : LinearMap.ker (p i) ≤ S := le_sup_left
    exact hleft (LinearMap.mem_ker.mpr (by
      rw [map_sub, map_smul, hr, sub_self]))
  have h₂ : (r - σ c) • x ∈ S := by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc
    exact Submodule.mem_sup.mpr ⟨a • x, LinearMap.mem_ker.mpr (kill i a ha x),
      b • x, LinearMap.mem_ker.mpr (kill j b hb x), by rw [← add_smul, hab]⟩
  have hsum : y - σ c • x ∈ S := by
    have he : y - σ c • x = (y - r • x) + (r - σ c) • x := by rw [sub_smul]; abel
    rw [he]
    exact S.add_mem h₁ h₂
  have finish (d : K) (hd : d ≠ 0) (hm : y - σ d • x ∈ S) :
      ∃ c : K, c ≠ 0 ∧ ∃ w : T, p i w = σ c • p i x ∧ p j w = p j y := by
    have hm' : σ d • x - y ∈ S := by simpa only [neg_sub] using S.neg_mem hm
    obtain ⟨w, hw, hw'⟩ := (pair_lift_iff p i j (σ d • x) y).mpr hm'
    exact ⟨d, hd, w, by rw [hw, map_smul], hw'⟩
  by_cases hc0 : c = 0
  · have hyS : y ∈ S := by simpa [hc0] using hsum
    obtain ⟨s, hs⟩ := hy x
    have hz : x - s • y ∈ S := by
      have hright : LinearMap.ker (p j) ≤ S := le_sup_right
      exact hright (LinearMap.mem_ker.mpr (by
        rw [map_sub, map_smul, hs, sub_self]))
    have hxS : x ∈ S := by
      simpa only [sub_add_cancel] using S.add_mem hz (S.smul_mem s hyS)
    apply finish 1 one_ne_zero
    simpa only [map_one, one_smul] using S.sub_mem hyS hxS
  · exact finish c hc0 hsum

/-- Lift a generator on each component to one section which generates on
all components. This proves existence, rather than assuming a tuple of
compatible trivializations. -/
theorem forest_cyclic (h : ScalarIntersections (adj := adj) σ I)
    (forest : LeafPeelable adj)
    (kill : ∀ i r, r ∈ I i → ∀ x : T, p i (r • x) = 0)
    (cyc : ∀ i, ∃ x : T, ∀ t : T, ∃ r : R, p i t = r • p i x) :
    ∃ x : T, ∀ i t, ∃ r : R, p i t = r • p i x := by
  classical
  have aux : ∀ n : ℕ, ∀ s : Finset ι, s.card ≤ n →
      ∃ y : T, ∀ j ∈ s, CyclicAt (p := p) j y := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have he := Finset.card_eq_zero.mp (show s.card = 0 by omega)
      subst s
      exact ⟨0, by simp⟩
    | succ n ih =>
      intro s hs
      by_cases empty : s = ∅
      · subst s
        exact ⟨0, by simp⟩
      obtain ⟨i, hi, leaf⟩ := forest s (Finset.ne_empty_iff_nonempty.mp empty)
      have small : (s.erase i).card ≤ n := by rw [Finset.card_erase_of_mem hi]; omega
      obtain ⟨y, hy⟩ := ih (s.erase i) small
      obtain ⟨x, hx⟩ := cyc i
      have step : ∃ c : K, c ≠ 0 ∧ ∃ w : T, p i w = σ c • p i x ∧
          ∀ j ∈ s.erase i, adj i j → p j w = p j y := by
        by_cases H : ∃ j ∈ s.erase i, adj i j
        · obtain ⟨j, hj, e⟩ := H
          obtain ⟨c, hc, w, hw, hw'⟩ := match_pair h kill e hx (hy j hj)
          refine ⟨c, hc, w, hw, ?_⟩
          intro k hk ek
          have he := leaf k (Finset.mem_of_mem_erase hk) j (Finset.mem_of_mem_erase hj) ek e
          subst k
          exact hw'
        · exact ⟨1, one_ne_zero, x, by rw [map_one, one_smul],
            fun j hj e => (H ⟨j, hj, e⟩).elim⟩
      obtain ⟨c, hc, w, hw, hw'⟩ := step
      obtain ⟨u, hu, hu', _⟩ := localize_correction p (separated h kill) i (s.erase i)
        (by simp) (w - y) (by intro j hj e; rw [map_sub, hw' j hj e, sub_self])
      refine ⟨u + y, ?_⟩
      intro k hk t
      by_cases he : k = i
      · subst k
        obtain ⟨a, ha⟩ := hx t
        refine ⟨a * σ (c⁻¹), ?_⟩
        have eq : p i (u+y) = σ c • p i x := by
          rw [map_add, hu, map_sub, sub_add_cancel, hw]
        rw [eq, mul_smul, ← mul_smul (σ (c⁻¹)) (σ c), ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
        exact ha
      · have hk' := Finset.mem_erase.mpr ⟨he, hk⟩
        obtain ⟨a, ha⟩ := hy k hk' t
        exact ⟨a, by rw [map_add, hu' k hk', zero_add]; exact ha⟩
  obtain ⟨x, hx⟩ := aux (Fintype.card ι) Finset.univ (by simp)
  exact ⟨x, fun i => hx i (Finset.mem_univ _)⟩

/-- Combine finitely many multipliers in the same ideal. -/
theorem multiplier_one (J : Ideal R) (I : ι → Ideal R)
    (h : ∀ i, ∃ a ∈ J, a - 1 ∈ I i) : ∃ a ∈ J, ∀ i, a - 1 ∈ I i := by
  classical
  have aux (s : Finset ι) : ∃ a ∈ J, ∀ i ∈ s, a - 1 ∈ I i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, J.zero_mem, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a, ha, hₐ⟩ := ih
      obtain ⟨b, hb, hᵦ⟩ := h i
      refine ⟨a+b-a*b, J.sub_mem (J.add_mem ha hb) (J.mul_mem_right b ha), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        rw [show a+b-a*b-1 = (b-1)*(1-a) by ring]
        exact (I i).mul_mem_right _ hᵦ
      · rw [show a+b-a*b-1 = (a-1)*(1-b) by ring]
        exact (I j).mul_mem_right _ (hₐ j hj)
  obtain ⟨a, ha, hₐ⟩ := aux Finset.univ
  exact ⟨a, ha, fun i => hₐ i (Finset.mem_univ _)⟩

/-- The determinant trick shrinks an affine open without losing any of
the components. The single multiplier works on their entire union. -/
theorem cyclic_near_forest [IsNoetherian R T]
    (h : ScalarIntersections (adj := adj) σ I) (forest : LeafPeelable adj)
    (ker : ∀ i, LinearMap.ker (p i) = I i • (⊤ : Submodule R T))
    (cyc : ∀ i, ∃ x : T, ∀ t : T, ∃ r : R, p i t = r • p i x) :
    ∃ x : T, ∃ a : R, (∀ i, a - 1 ∈ I i) ∧
      ∀ t : T, a • t ∈ Submodule.span R {x} := by
  have kill (i : ι) (r : R) (hr : r ∈ I i) (x : T) : p i (r • x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [ker i]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  obtain ⟨x, hx⟩ := forest_cyclic h forest kill cyc
  let P : Submodule R T := Submodule.span R {x}
  let J : Ideal R := {
    carrier := {a | ∀ t : T, a • t ∈ P}
    zero_mem' := by intro t; rw [zero_smul]; exact P.zero_mem
    add_mem' := by intro a b ha hb t; rw [add_smul]; exact P.add_mem (ha t) (hb t)
    smul_mem' := by
      intro b a ha t
      change (b*a) • t ∈ P
      rw [mul_smul]
      exact P.smul_mem b (ha t) }
  have lift (i : ι) : ∃ a ∈ J, a - 1 ∈ I i := by
    have hle : (⊤ : Submodule R T) ≤ P ⊔ I i • (⊤ : Submodule R T) := by
      intro t _
      obtain ⟨r, hr⟩ := hx i t
      refine Submodule.mem_sup.mpr ⟨r • x, Submodule.smul_mem _ r (Submodule.subset_span (by simp)),
        t - r • x, ?_, by abel⟩
      rw [← ker i]
      exact LinearMap.mem_ker.mpr (by rw [map_sub, map_smul, hr, sub_self])
    obtain ⟨a, ha, hmul⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      (I := I i) (N := P) (N' := ⊤) (P := ⊤)
      (IsNoetherian.noetherian (⊤ : Submodule R T)) le_rfl hle
    exact ⟨a, fun t => hmul (Submodule.smul_mem_pointwise_smul t a ⊤ Submodule.mem_top), ha⟩
  obtain ⟨a, ha, hₐ⟩ := multiplier_one J I lift
  exact ⟨x, a, hₐ, ha⟩

end QHD.Algebra

#print axioms QHD.Algebra.forest_cyclic
#print axioms QHD.Algebra.multiplier_one
#print axioms QHD.Algebra.cyclic_near_forest
