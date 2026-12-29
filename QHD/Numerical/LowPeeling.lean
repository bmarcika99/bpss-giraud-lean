import QHD.Numerical.ResolutionWeights
import QHD.Numerical.Peeling

/-! A direct replacement for the path-concavity part of BPSS §3.1.
Peel from max(E', floor Z_K) down to floor Z_K. Among the extra vertices
choose one of minimal z_i. If every extra vertex has more than one unit
of intersection with the remaining cycle after removal, the minimal
level is closed under adjacency, which contradicts a node.
This avoids any explicit path or tree-rooting lemma. -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Intersection

def offRow (M : Intersection ι) (x : RCycle ι) (i : ι) : ℚ :=
  ∑ j, (M.offWeight i j : ℚ) * x j

theorem row_split (M : Intersection ι) (x : RCycle ι) (i : ι) :
    M.row x i = (M.entry i i : ℚ) * x i + M.offRow x i := by
  classical
  unfold row offRow
  calc
    (∑ j, (M.entry i j : ℚ) * x j) =
        ∑ j, ((if j = i then (M.entry i i : ℚ) * x i else 0) + (M.offWeight i j : ℚ) * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp [offWeight]
      · simp [offWeight, h, Ne.symm h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

theorem low_offRow_le (M : Intersection ι) {z : RCycle ι} (hz : M.IsAnticanonical z)
    {i : ι} (hd : M.entry i i ≤ -2) (hl : z i < 1) : M.offRow z i ≤ 2 * z i := by
  have he := hz i
  rw [M.row_split] at he
  have hd' : (M.entry i i : ℚ) ≤ -2 := by exact_mod_cast hd
  have hh := mul_nonpos_of_nonpos_of_nonneg (show (M.entry i i : ℚ) + 2 ≤ 0 by linarith)
    (show 0 ≤ 1 - z i by linarith)
  nlinarith only [he, hh]

def floorCycle (z : RCycle ι) : ICycle ι := fun i => Int.floor (z i)

def maxFloorInner (M : Intersection ι) (z : RCycle ι) : ICycle ι :=
  fun i => max (M.innerCycle i) (floorCycle z i)

theorem floorCycle_nonneg (z : RCycle ι) (hz : ∀ i, 0 ≤ z i) : 0 ≤ floorCycle z := by
  intro i
  exact Int.le_floor.mpr (by simpa using hz i)

theorem floor_le_maxFloorInner (M : Intersection ι) (z : RCycle ι) :
    floorCycle z ≤ M.maxFloorInner z := fun i => le_max_right _ _

/-- The extra coordinates in any intermediate cycle are precisely some
of the low-coefficient nonleaves. -/
theorem extra_coordinate (M : Intersection ι) {z : RCycle ι} {x : ICycle ι}
    (hpos : ∀ i, 0 < z i) (hupper : x ≤ M.maxFloorInner z) {i : ι}
    (hi : floorCycle z i < x i) :
    x i = 1 ∧ floorCycle z i = 0 ∧ z i < 1 ∧ 2 ≤ M.valency i := by
  have hn : (0 : ℤ) ≤ floorCycle z i :=
    floorCycle_nonneg z (fun j => le_of_lt (hpos j)) i
  have hh := hupper i
  change x i ≤ max (if 2 ≤ M.valency i then 1 else 0) (floorCycle z i) at hh
  by_cases hd : 2 ≤ M.valency i
  · rw [if_pos hd] at hh
    have hx : x i ≤ 1 := by
      by_cases h : floorCycle z i ≤ 1
      · simpa [max_eq_left h] using hh
      · rw [max_eq_right (le_of_not_ge h)] at hh
        exact False.elim ((not_lt_of_ge hh) hi)
    have hx' : x i = 1 := by omega
    have hf : floorCycle z i = 0 := by omega
    have hl : z i < (1 : ℚ) := by
      have h : Int.floor (z i) < 1 := by
        change floorCycle z i < 1
        omega
      simpa using (Int.floor_lt.mp h)
    exact ⟨hx',hf,hl,hd⟩
  · rw [if_neg hd, max_eq_right hn] at hh
    exact False.elim ((not_lt_of_ge hh) hi)

theorem extra_sub_basis_ge_floor (M : Intersection ι) {z : RCycle ι} {x : ICycle ι}
    (hl : floorCycle z ≤ x) {i : ι} (hi : floorCycle z i < x i) :
    floorCycle z ≤ x - basisCycle i := by
  intro j
  change floorCycle z j ≤ x j - basisCycle i j
  by_cases h : j = i
  · subst j
    rw [basisCycle_same]
    omega
  · rw [basisCycle_other h, sub_zero]
    exact hl j

/-- At a component whose current coefficient is one, the intersection
with the cycle after its removal is the off-diagonal row of the old cycle. -/
theorem offRow_remove_one (M : Intersection ι) {x : ICycle ι} {i : ι}
    (hi : x i = 1) : M.offRow (castCycle x) i = (M.irow (x-basisCycle i) i : ℚ) := by
  have h := M.row_split (castCycle x) i
  have h' : M.row (castCycle (x-basisCycle i)) i = M.row (castCycle x) i - (M.entry i i : ℚ) := by
    rw [castCycle_sub, M.row_sub, M.row_basis]
  rw [M.row_cast] at h'
  simp only [castCycle_apply, hi, Int.cast_one, mul_one] at h
  linarith

/-- The minimum-level peeling lemma. No rationality or ADE classification
is needed; the diagonal bound is needed only at the extra vertices. -/
theorem low_peel (M : Intersection ι) {z : RCycle ι} (hz : M.IsAnticanonical z)
    (hpos : ∀ i, 0 < z i) (hc : M.CutConnected)
    (hdiag : ∀ i, 2 ≤ M.valency i → M.entry i i ≤ -2)
    (hnode : ∃ i, 3 ≤ M.valency i) {x : ICycle ι}
    (hl : floorCycle z ≤ x) (hu : x ≤ M.maxFloorInner z) (hne : x ≠ floorCycle z) :
    ∃ i, floorCycle z i < x i ∧ M.irow (x-basisCycle i) i ≤ 1 := by
  classical
  by_contra hfail
  let T : Finset ι := Finset.univ.filter (fun i => floorCycle z i < x i)
  have hT : ∀ i, i ∈ T ↔ floorCycle z i < x i := by intro i; simp [T]
  have hTne : T.Nonempty := by
    by_contra h
    apply hne
    funext i
    apply le_antisymm _ (hl i)
    exact le_of_not_gt (fun hi => h ⟨i,(hT i).mpr hi⟩)
  obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image T z hTne
  let S : Finset ι := T.filter (fun i => z i = z p)
  have hS : ∀ i, i ∈ S ↔ i ∈ T ∧ z i = z p := by intro i; simp [S]
  have hSne : S.Nonempty := ⟨p,(hS p).mpr ⟨hp,rfl⟩⟩
  have hcoef : ∀ i ∈ S, ∀ j, z i * (x j : ℚ) ≤ z j := by
    intro i hi j
    have hdata := M.extra_coordinate hpos hu ((hT i).mp ((hS i).mp hi).1)
    by_cases hj : j ∈ T
    · have hJ := M.extra_coordinate hpos hu ((hT j).mp hj)
      have hm := hmin j hj
      rw [← ((hS i).mp hi).2] at hm
      simpa [hJ.1] using hm
    · have he : x j = floorCycle z j := le_antisymm (le_of_not_gt (fun hj' => hj ((hT j).mpr hj'))) (hl j)
      have hX : 0 ≤ (x j : ℚ) := by
        exact_mod_cast ((floorCycle_nonneg z (fun a => le_of_lt (hpos a)) j).trans (hl j))
      have hF : (x j : ℚ) ≤ z j := by rw [he]; exact Int.floor_le _
      have hmul := mul_nonneg (show 0 ≤ 1 - z i by linarith [hdata.2.2.1]) hX
      nlinarith only [hmul,hF]
  have hcoef_strict : ∀ i ∈ S, ∀ j ∉ T, z i * (x j : ℚ) < z j := by
    intro i hi j hj
    have hdata := M.extra_coordinate hpos hu ((hT i).mp ((hS i).mp hi).1)
    have he : x j = floorCycle z j := le_antisymm (le_of_not_gt (fun hj' => hj ((hT j).mpr hj'))) (hl j)
    have hX : 0 ≤ (x j : ℚ) := by
      exact_mod_cast ((floorCycle_nonneg z (fun a => le_of_lt (hpos a)) j).trans (hl j))
    have hF : (x j : ℚ) ≤ z j := by rw [he]; exact Int.floor_le _
    by_cases hx : (x j : ℚ) = 0
    · rw [hx,mul_zero]
      exact hpos j
    · have hmul := mul_pos (show 0 < 1 - z i by linarith [hdata.2.2.1])
        (lt_of_le_of_ne hX (Ne.symm hx))
      nlinarith only [hmul,hF]
  have hclosed : ∀ i ∈ S, ∀ j, M.Adjacent i j → j ∈ S := by
    intro i hi j hij
    have hiT := (hT i).mp ((hS i).mp hi).1
    have hdata := M.extra_coordinate hpos hu hiT
    have hbad : 2 ≤ M.irow (x-basisCycle i) i := by
      have h : ¬ M.irow (x-basisCycle i) i ≤ 1 := fun h => hfail ⟨i,hiT,h⟩
      omega
    have hrow : (2 : ℚ) ≤ M.offRow (castCycle x) i := by
      rw [M.offRow_remove_one hdata.1]
      exact_mod_cast hbad
    have hlow := M.low_offRow_le hz (hdiag i hdata.2.2.2) hdata.2.2.1
    have hmul := mul_le_mul_of_nonneg_left hrow (le_of_lt (hpos i))
    let gap : ι → ℚ := fun a => (M.offWeight i a : ℚ) * (z a - z i * (x a : ℚ))
    have hgap : ∀ a, 0 ≤ gap a := by
      intro a
      exact mul_nonneg (by exact_mod_cast M.offWeight_nonneg i a) (sub_nonneg.mpr (hcoef i hi a))
    have hsum : ∑ a, gap a = M.offRow z i - z i * M.offRow (castCycle x) i := by
      unfold offRow
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      simp only [gap,castCycle_apply]
      ring
    have hsumle : ∑ a, gap a ≤ 0 := by rw [hsum]; linarith
    have hsingle : gap j ≤ ∑ a, gap a := Finset.single_le_sum (fun a _ => hgap a) (Finset.mem_univ j)
    have hweight : (0 : ℚ) < (M.offWeight i j : ℚ) := by exact_mod_cast M.offWeight_pos hij
    have heq : z j = z i * (x j : ℚ) := by
      have hle := hsingle.trans hsumle
      have hge := hcoef i hi j
      by_contra he
      have hlt : z i * (x j : ℚ) < z j := lt_of_le_of_ne hge (Ne.symm he)
      have hp' : 0 < gap j := mul_pos hweight (sub_pos.mpr hlt)
      exact (not_lt_of_ge hle) hp'
    have hjT : j ∈ T := by
      by_contra h
      exact (ne_of_lt (hcoef_strict i hi j h)) heq.symm
    have hjdata := M.extra_coordinate hpos hu ((hT j).mp hjT)
    have hji : z j = z i := by simpa [hjdata.1] using heq
    exact (hS j).mpr ⟨hjT,hji.trans ((hS i).mp hi).2⟩
  have hproper : S ≠ Finset.univ := by
    intro he
    obtain ⟨i,hi⟩ := hnode
    have hiS : i ∈ S := by rw [he]; exact Finset.mem_univ _
    have hdata := M.extra_coordinate hpos hu ((hT i).mp ((hS i).mp hiS).1)
    have hall : ∀ j, z j = z i := by
      intro j
      have hjS : j ∈ S := by rw [he]; exact Finset.mem_univ _
      exact ((hS j).mp hjS).2.trans ((hS i).mp hiS).2.symm
    have hrow : M.offRow z i = (M.valency i : ℚ) * z i := by
      unfold offRow valency
      push_cast
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hall j]
    have hh := M.low_offRow_le hz (hdiag i hdata.2.2.2) hdata.2.2.1
    rw [hrow] at hh
    have hi' : (3 : ℚ) ≤ (M.valency i : ℚ) := by exact_mod_cast hi
    have hmul := mul_le_mul_of_nonneg_right hi' (le_of_lt (hpos i))
    linarith [hpos i]
  obtain ⟨i,hi,j,hj,hij⟩ := hc S hSne hproper
  have hne' : i ≠ j := by intro h; subst j; exact hj hi
  exact hj (hclosed i hi j ⟨hne',hij⟩)

/-- Induction from floor Z_K to max(E',floor Z_K), with the geometric
restriction exact sequence supplied as an explicit extension hypothesis. -/
theorem max_floor_induction (M : Intersection ι) {z : RCycle ι} (hz : M.IsAnticanonical z)
    (hpos : ∀ i, 0 < z i) (hc : M.CutConnected)
    (hdiag : ∀ i, 2 ≤ M.valency i → M.entry i i ≤ -2)
    (hnode : ∃ i, 3 ≤ M.valency i)
    (H : ICycle ι → Prop) (base : H (floorCycle z))
    (extend : ∀ x i, floorCycle z ≤ x → x ≤ M.maxFloorInner z → floorCycle z i < x i →
      M.irow (x-basisCycle i) i ≤ 1 → H (x-basisCycle i) → H x) :
    H (M.maxFloorInner z) := by
  classical
  have aux : ∀ n : ℕ, ∀ x : ICycle ι, floorCycle z ≤ x → x ≤ M.maxFloorInner z →
      mass x - mass (floorCycle z) ≤ (n : ℤ) → H x := by
    intro n
    induction n with
    | zero =>
      intro x hl hu hb
      by_cases he : x = floorCycle z
      · simpa [he] using base
      · obtain ⟨i,hi,_⟩ := M.low_peel hz hpos hc hdiag hnode hl hu he
        have hm := mass_mono (M.extra_sub_basis_ge_floor hl hi)
        rw [mass_sub_basis] at hm
        omega
    | succ n ih =>
      intro x hl hu hb
      by_cases he : x = floorCycle z
      · simpa [he] using base
      · obtain ⟨i,hi,hgood⟩ := M.low_peel hz hpos hc hdiag hnode hl hu he
        apply extend x i hl hu hi hgood
        apply ih (x-basisCycle i) (M.extra_sub_basis_ge_floor hl hi)
        · intro j
          have hj : 0 ≤ basisCycle i j := by by_cases h : j = i <;> simp [basisCycle,h]
          change x j - basisCycle i j ≤ M.maxFloorInner z j
          exact (sub_le_self _ hj).trans (hu j)
        · rw [mass_sub_basis]
          omega
  exact aux (mass (M.maxFloorInner z) - mass (floorCycle z)).toNat _
    (M.floor_le_maxFloorInner z) le_rfl (by omega)

end Intersection

#print axioms Intersection.low_peel
#print axioms Intersection.max_floor_induction

end QHD.Numerical
