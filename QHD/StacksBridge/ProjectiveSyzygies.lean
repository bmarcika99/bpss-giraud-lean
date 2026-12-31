import QHD.StacksBridge.NoetherHilbert

/-! # The first two Koszul conditions in high homogeneous degree

Apply the ascending chain argument from NoetherRees to the socle of
a homogeneous subquotient. For the first relations, eliminate one
generator x using the socle bound modulo x, then solve the remaining
relations inside the annihilator of x. The bounds are independent of
the other grading.
-/

noncomputable section

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]
  {a b : Finset R} {C D : Grid K R}

def socleGrid (b : Finset R) (C D : Grid K R) : Grid K R := fun p n =>
  { carrier := {z | z ∈ C p n ∧ ∀ x ∈ b, x * z ∈ D p (n + 1)}
    zero_mem' := ⟨(C p n).zero_mem, fun x _ => by rw [mul_zero]; exact (D p _).zero_mem⟩
    add_mem' := fun {z w} hz hw =>
      ⟨(C p n).add_mem hz.1 hw.1, fun x hx => by
        rw [mul_add]
        exact (D p _).add_mem (hz.2 x hx) (hw.2 x hx)⟩
    smul_mem' := fun r z hz =>
      ⟨(C p n).smul_mem r hz.1, fun x hx => by
        rw [mul_smul_comm]
        exact (D p _).smul_mem r (hz.2 x hx)⟩ }

theorem socle_stable (hc : Stable a b C) (hd : Stable a b D) :
    Stable a b (socleGrid b C D) := by
  constructor
  · intro y hy p n z hz
    refine ⟨hc.1 y hy p n z hz.1, fun x hx => ?_⟩
    rw [mul_left_comm]
    exact hd.1 y hy p _ _ (hz.2 x hx)
  · intro y hy p n z hz
    refine ⟨hc.2 y hy p n z hz.1, fun x hx => ?_⟩
    rw [mul_left_comm]
    exact hd.2 y hy p _ _ (hz.2 x hx)

theorem socle_bound (hc : Stable a b C) (hd : Stable a b D)
    (hC : C ≤ blocks K a b) (hD : D ≤ C) :
    ∃ N, ∀ p n, N ≤ n → ∀ z ∈ C p n, (∀ x ∈ b, x * z ∈ D p (n + 1)) → z ∈ D p n := by
  have hs : socleGrid b C D ≤ C := fun _ _ _ h => h.1
  have hds : D ≤ socleGrid b C D :=
    fun p n z hz => ⟨hD p n hz, fun x hx => hd.2 x hx p n z hz⟩
  have hk : Kills b ∅ (socleGrid b C D) D := fun x hx _ _ _ _ hz => hz.2 x hx
  obtain ⟨N, hN⟩ := vertical_bound (socle_stable hc hd) hd hk (hs.trans hC) hds
  refine ⟨N, fun p n hn z hz hx => ?_⟩
  rw [← hN p n hn]
  exact ⟨hz, hx⟩

/-- Solve x w = v(x) modulo D for a compatible family indexed by s.
Generators in b outside s already annihilate C/D. -/
theorem syzygy_bound (s : Finset R) (hs : s ⊆ b) (hc : Stable a b C) (hd : Stable a b D)
    (hC : C ≤ blocks K a b) (hD : D ≤ C) (hk : Kills b s C D) :
    ∃ N, ∀ p n, N ≤ n → ∀ v : R → R, (∀ x ∈ s, v x ∈ C p (n + 1)) →
      (∀ x ∈ s, ∀ y ∈ s, x * v y - y * v x ∈ D p (n + 2)) →
      ∃ w ∈ C p n, ∀ x ∈ s, v x - x * w ∈ D p (n + 1) := by
  classical
  induction s using Finset.induction_on generalizing C D with
  | empty => exact ⟨0, fun p n _ _ _ _ => ⟨0, (C p n).zero_mem, by simp⟩⟩
  | @insert x s hx ih =>
    have hxb := hs (Finset.mem_insert_self x s)
    have hsb := (Finset.subset_insert x s).trans hs
    have hl : lower x C D ≤ C := fun _ _ => inf_le_left
    have hdl : D ≤ lower x C D := fun p n z hz =>
      lower_mem.mpr ⟨hD p n hz, hd.2 x hxb p n z hz⟩
    obtain ⟨M, hM⟩ := socle_bound hc (upper_stable x hc hd) hC (upper_le hxb hc hD)
    obtain ⟨N, hN⟩ := ih (C := lower x C D) (D := D) hsb
      (lower_stable x hc hd) hd (hl.trans hC) hdl (kills_lower hk)
    refine ⟨max M N, fun p n hn v hv he => ?_⟩
    have hx' := Finset.mem_insert_self x s
    have hu : v x ∈ upper x C D p (n + 1) := by
      refine hM p (n + 1) (by omega) _ (hv x hx') (fun y hy => ?_)
      by_cases hy' : y ∈ insert x s
      · exact upper_mem.mpr ⟨_, he y hy' x hx', v y, hv y hy', sub_add_cancel _ _⟩
      · exact le_upper x C D p _ (hk y hy hy' p _ _ (hv x hx'))
    obtain ⟨d, hd', w, hw, hw'⟩ := upper_mem.mp hu
    have ex : v x - x * w ∈ D p (n + 1) := by rw [← hw', add_sub_cancel_right]; exact hd'
    let r : R → R := fun y => v y - y * w
    have hr (y : R) (hy : y ∈ s) : r y ∈ lower x C D p (n + 1) := by
      have hy' : y ∈ insert x s := (Finset.subset_insert x s) hy
      refine lower_mem.mpr ⟨(C p _).sub_mem (hv y hy') (hc.2 y (hsb hy) p n w hw), ?_⟩
      rw [show x * r y = (x * v y - y * v x) + y * (v x - x * w) by unfold r; ring]
      exact (D p _).add_mem (he x hx' y hy') (hd.2 y (hsb hy) p _ _ ex)
    have er (y : R) (hy : y ∈ s) (z : R) (hz : z ∈ s) :
        y * r z - z * r y ∈ D p (n + 2) := by
      rw [show y * r z - z * r y = y * v z - z * v y by unfold r; ring]
      exact he y ((Finset.subset_insert x s) hy) z ((Finset.subset_insert x s) hz)
    obtain ⟨u, hu, eu⟩ := hN p n (by omega) r hr er
    obtain ⟨huc, hux⟩ := lower_mem.mp hu
    refine ⟨w + u, (C p n).add_mem hw huc, fun y hy => ?_⟩
    rw [show v y - y * (w + u) = (v y - y * w) - y * u by ring]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (D p _).sub_mem ex hux
    · exact eu y hy

end QHD.StacksBridge.Noether
