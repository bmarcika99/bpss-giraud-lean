import QHD.Numerical.LowPeeling

/-! Strengthen the Stage 3 minimum-level peeling proof for use with
GLOBAL H^1(O(-D)). Degree >= -1 suffices for finite-cycle H^1 induction,
but global restriction also involves H^0 of the component quotient.
Maintain connected support, so every noninitial addition has intersection
EXACTLY one, and handle a first component separately. -/

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cut property on the positive support of a cycle. The empty and
singleton supports satisfy it vacuously. -/
def ConnectedSupport (M : Intersection ι) (x : ICycle ι) : Prop :=
  ∀ s : Finset ι, (∃ a ∈ s, 0 < x a) → (∃ b ∉ s, 0 < x b) →
    ∃ a ∈ s, ∃ b ∉ s, 0 < x a ∧ 0 < x b ∧ M.Adjacent a b

/-- Any support containing all nonleaves is connected. A hypothetical
separation is extended by the zero vertices adjacent to one side. Since
such vertices have at most one neighbor, this makes a cut in the full graph. -/
theorem connectedSupport_of_inner (M : Intersection ι) (hc : M.CutConnected)
    {x : ICycle ι} (hx : M.innerCycle ≤ x) : M.ConnectedSupport x := by
  classical
  intro s hleft hright
  by_contra hn
  let T : Finset ι := Finset.univ.filter (fun a =>
    (a ∈ s ∧ 0 < x a) ∨ ∃ b ∈ s, 0 < x b ∧ M.Adjacent b a)
  have hT : ∀ a, a ∈ T ↔ (a ∈ s ∧ 0 < x a) ∨
      ∃ b ∈ s, 0 < x b ∧ M.Adjacent b a := by intro a; simp [T]
  have hposmem : ∀ a ∈ T, 0 < x a → a ∈ s := by
    intro a ha hxa
    rcases (hT a).mp ha with h | ⟨b,hb,hxb,hba⟩
    · exact h.1
    · by_contra h
      exact hn ⟨b,hb,a,h,hxb,hxa,hba⟩
  have hclosed : ∀ a ∈ T, ∀ b, M.Adjacent a b → b ∈ T := by
    intro a ha b hab
    by_cases hxa : 0 < x a
    · exact (hT b).mpr (Or.inr ⟨a,hposmem a ha hxa,hxa,hab⟩)
    · rcases (hT a).mp ha with h | ⟨p,hp,hxp,hpa⟩
      · exact False.elim (hxa h.2)
      · by_cases he : b = p
        · subst b
          exact (hT p).mpr (Or.inl ⟨hp,hxp⟩)
        · have hv := M.valency_ge_two hab (M.adjacent_symm hpa) he
          have hh := hx a
          change (if 2 ≤ M.valency a then 1 else 0) ≤ x a at hh
          rw [if_pos hv] at hh
          omega
  obtain ⟨a,ha,hxa⟩ := hleft
  obtain ⟨b,hb,hxb⟩ := hright
  have hne : T.Nonempty := ⟨a,(hT a).mpr (Or.inl ⟨ha,hxa⟩)⟩
  have hproper : T ≠ Finset.univ := by
    intro he
    have hm : b ∈ T := by rw [he]; exact Finset.mem_univ _
    exact hb (hposmem b hm hxb)
  obtain ⟨p,hp,q,hq,hpq⟩ := hc T hne hproper
  have hne' : p ≠ q := by intro he; subst q; exact hq hp
  exact hq (hclosed p hp q ⟨hne',hpq⟩)

/-- The integer off-diagonal row when the current coefficient is one. -/
theorem remove_one_row_sum (M : Intersection ι) {x : ICycle ι} {i : ι}
    (hi : x i = 1) : M.irow (x-basisCycle i) i = ∑ j, M.offWeight i j * x j := by
  have h := M.offRow_remove_one hi
  have hc : ((∑ j, M.offWeight i j * x j : ℤ) : ℚ) = M.offRow (castCycle x) i := by
    unfold offRow
    push_cast <;> rfl
  exact_mod_cast (h.symm.trans hc.symm)

/-- One positive adjacent coordinate contributes at least one. -/
theorem remove_one_row_ge_one (M : Intersection ι) {x : ICycle ι} {i j : ι}
    (hx : 0 ≤ x) (hi : x i = 1) (hj : 0 < x j) (hij : M.Adjacent i j) :
    1 ≤ M.irow (x-basisCycle i) i := by
  have hp := mul_pos (M.offWeight_pos hij) hj
  rw [M.remove_one_row_sum hi]
  have hsum : M.offWeight i j * x j ≤ ∑ a, M.offWeight i a * x a :=
    Finset.single_le_sum (fun a _ => mul_nonneg (M.offWeight_nonneg i a) (hx a))
      (Finset.mem_univ j)
  omega

/-- With row at most one the removed vertex has at most one neighbor
in the remaining positive support, even for integral weighted edges. -/
theorem remove_one_unique_neighbor (M : Intersection ι) {x : ICycle ι} {i j l : ι}
    (hx : 0 ≤ x) (hi : x i = 1) (hrow : M.irow (x-basisCycle i) i ≤ 1)
    (hj : 0 < x j) (hl : 0 < x l) (hij : M.Adjacent i j) (hil : M.Adjacent i l) : j = l := by
  classical
  by_contra hn
  have hp := mul_pos (M.offWeight_pos hij) hj
  have hq := mul_pos (M.offWeight_pos hil) hl
  rw [M.remove_one_row_sum hi] at hrow
  have hs : M.offWeight i j * x j + M.offWeight i l * x l ≤
      ∑ a, M.offWeight i a * x a := by
    calc
      _ = ∑ a ∈ ({j,l} : Finset ι), M.offWeight i a * x a := by simp [hn]
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ _
        · intro a _ _; exact mul_nonneg (M.offWeight_nonneg i a) (hx a)
  omega

/-- Positive coordinates after removal are exactly the old positive
coordinates other than i. -/
theorem positive_after_remove {x : ICycle ι} {i j : ι} (hi : x i = 1) :
    0 < (x-basisCycle i) j ↔ j ≠ i ∧ 0 < x j := by
  by_cases he : j = i
  · subst j; simp [hi]
  · simp [he, basisCycle_other he]

/-- Removing the sole possible support-leaf preserves the connected-cut
property. A putative cut of the remaining support would force the removed
vertex to have a positive neighbor on BOTH sides: apply connectedness of
the old support after assigning that vertex first to one side, then the other. -/
theorem connectedSupport_remove (M : Intersection ι) {x : ICycle ι} {i : ι}
    (hc : M.ConnectedSupport x) (hx : 0 ≤ x) (hi : x i = 1)
    (hrow : M.irow (x-basisCycle i) i ≤ 1) : M.ConnectedSupport (x-basisCycle i) := by
  classical
  intro s hleft hright
  by_contra hn
  obtain ⟨a,ha,hya⟩ := hleft
  obtain ⟨b,hb,hyb⟩ := hright
  have hxa := (positive_after_remove hi).mp hya
  have hxb := (positive_after_remove hi).mp hyb
  obtain ⟨p,hp,q,hq,hxp,hxq,hpq⟩ := hc (s.erase i)
    ⟨a,Finset.mem_erase.mpr ⟨hxa.1,ha⟩,hxa.2⟩
    ⟨b,fun h => hb (Finset.mem_erase.mp h).2,hxb.2⟩
  have hp' := Finset.mem_erase.mp hp
  have hqi : q = i := by
    by_contra he
    have hqs : q ∉ s := fun h => hq (Finset.mem_erase.mpr ⟨he,h⟩)
    exact hn ⟨p,hp'.2,q,hqs,(positive_after_remove hi).mpr ⟨hp'.1,hxp⟩,
      (positive_after_remove hi).mpr ⟨he,hxq⟩,hpq⟩
  obtain ⟨u,hu,v,hv,hxu,hxv,huv⟩ := hc (insert i s)
    ⟨a,Finset.mem_insert.mpr (Or.inr ha),hxa.2⟩
    ⟨b,by simp [hxb.1,hb],hxb.2⟩
  have hv' : v ≠ i ∧ v ∉ s := by simpa using hv
  have hui : u = i := by
    by_contra he
    have hus : u ∈ s := (Finset.mem_insert.mp hu).resolve_left he
    exact hn ⟨u,hus,v,hv'.2,(positive_after_remove hi).mpr ⟨he,hxu⟩,
      (positive_after_remove hi).mpr ⟨hv'.1,hxv⟩,huv⟩
  rw [hqi] at hpq
  rw [hui] at huv
  have he := M.remove_one_unique_neighbor hx hi hrow hxp hxv (M.adjacent_symm hpq) huv
  exact hv'.2 (he ▸ hp'.2)

/-- In a connected nontrivial support the bound <= 1 is actually = 1. -/
theorem connected_remove_row_eq_one (M : Intersection ι) {x : ICycle ι} {i : ι}
    (hc : M.ConnectedSupport x) (hx : 0 ≤ x) (hi : x i = 1)
    (hrow : M.irow (x-basisCycle i) i ≤ 1) (hne : x-basisCycle i ≠ 0) :
    M.irow (x-basisCycle i) i = 1 := by
  classical
  have hprev := sub_basis_nonneg hx (show 0 < x i by omega)
  have hex : ∃ j, 0 < (x-basisCycle i) j := by
    by_contra hn
    apply hne
    funext j
    change (x-basisCycle i) j = (0 : ℤ)
    exact le_antisymm (le_of_not_gt (fun h => hn ⟨j,h⟩)) (hprev j)
  obtain ⟨j,hj⟩ := hex
  have hj' := (positive_after_remove hi).mp hj
  obtain ⟨a,ha,b,hb,hxa,hxb,hab⟩ := hc ({i} : Finset ι)
    ⟨i,by simp,by omega⟩ ⟨j,by simpa using hj'.1,hj'.2⟩
  have he : a = i := by simpa using ha
  subst a
  exact le_antisymm hrow (M.remove_one_row_ge_one hx hi hxb hab)

/-- Correct global vanishing induction. `first` is the H^1 vanishing for
O(-E_i), obtained from rationality and surjectivity of constants on E_i.
`extend` is used ONLY with intersection exactly one, so both cohomology
terms of the P^1 quotient O(-1) vanish. -/
theorem connected_max_floor_induction (M : Intersection ι) {z : RCycle ι}
    (hz : M.IsAnticanonical z) (hpos : ∀ i, 0 < z i) (hc : M.CutConnected)
    (hdiag : ∀ i, 2 ≤ M.valency i → M.entry i i ≤ -2)
    (hnode : ∃ i, 3 ≤ M.valency i)
    (H : ICycle ι → Prop) (base : H (floorCycle z)) (first : ∀ i, H (basisCycle i))
    (extend : ∀ x i, floorCycle z ≤ x → x ≤ M.maxFloorInner z → floorCycle z i < x i →
      M.irow (x-basisCycle i) i = 1 → H (x-basisCycle i) → H x) :
    H (M.maxFloorInner z) := by
  classical
  have hfloor := floorCycle_nonneg z (fun i => le_of_lt (hpos i))
  have aux : ∀ n : ℕ, ∀ x : ICycle ι, floorCycle z ≤ x → x ≤ M.maxFloorInner z →
      M.ConnectedSupport x → mass x - mass (floorCycle z) ≤ (n : ℤ) → H x := by
    intro n
    induction n with
    | zero =>
      intro x hl hu hconn hb
      by_cases he : x = floorCycle z
      · simpa [he] using base
      · obtain ⟨i,hi,_⟩ := M.low_peel hz hpos hc hdiag hnode hl hu he
        have hm := mass_mono (M.extra_sub_basis_ge_floor hl hi)
        rw [mass_sub_basis] at hm
        omega
    | succ n ih =>
      intro x hl hu hconn hb
      by_cases he : x = floorCycle z
      · simpa [he] using base
      · obtain ⟨i,hi,hrow⟩ := M.low_peel hz hpos hc hdiag hnode hl hu he
        have hxi := (M.extra_coordinate hpos hu hi).1
        have hx := hfloor.trans hl
        by_cases hp : x-basisCycle i = 0
        · have heq : x = basisCycle i := sub_eq_zero.mp hp
          simpa [heq] using first i
        · have hrow' := M.connected_remove_row_eq_one hconn hx hxi hrow hp
          apply extend x i hl hu hi hrow'
          apply ih (x-basisCycle i) (M.extra_sub_basis_ge_floor hl hi)
          · intro j
            have hj : 0 ≤ basisCycle i j := by by_cases h : j = i <;> simp [basisCycle,h]
            change x j - basisCycle i j ≤ M.maxFloorInner z j
            exact (sub_le_self _ hj).trans (hu j)
          · exact M.connectedSupport_remove hconn hx hxi hrow
          · rw [mass_sub_basis]
            omega
  have hconn : M.ConnectedSupport (M.maxFloorInner z) :=
    M.connectedSupport_of_inner hc (fun i => le_max_left _ _)
  exact aux (mass (M.maxFloorInner z) - mass (floorCycle z)).toNat _
    (M.floor_le_maxFloorInner z) le_rfl hconn (by omega)

end QHD.Numerical.Intersection

#print axioms QHD.Numerical.Intersection.connectedSupport_of_inner
#print axioms QHD.Numerical.Intersection.connectedSupport_remove
#print axioms QHD.Numerical.Intersection.connected_max_floor_induction
