import QHD.StacksBridge.ProjectiveSaturation
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Lattice.Fold

/-! # Patching homogeneous fractions in large degree

Given representatives on D₊(x), clear each denominator and the
finitely many discrepancies on double intersections. The first
Koszul condition descends the resulting representatives one degree
at a time. Both estimates hold for the same threshold in every row.
-/

noncomputable section

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]
  {a b : Finset R} {C D : Grid K R} {p n : ℕ}

def Represents (b : Finset R) (C D : Grid K R) (p n : ℕ) (z : R → R) : Prop :=
  ∃ w ∈ C p n, ∀ y ∈ b, OnChart D p n y (w - z y)

theorem represents_steps (hc : Stable a b C) (hd : Stable a b D) (p : ℕ) :
    Steps b (Represents b C D p) := by
  rintro x hx n z ⟨w, hw, e⟩
  refine ⟨x * w, hc.2 x hx p n _ hw, fun y hy => ?_⟩
  change OnChart D p (n + 1) y (x * w - x * z y)
  rw [← mul_sub]
  exact chart_step hd hx (e y hy)

theorem clears_one (hc : Stable a b C) (hd : Stable a b D) (z : R → R)
    (hz : ∀ x ∈ b, OnChart C p n x (z x))
    (he : ∀ x ∈ b, ∀ y ∈ b, OnOverlap D p n x y (z x - z y))
    (x : R) (hx : x ∈ b) : ∃ k : ℕ, Represents b C D p (n + k) (x ^ k • z) := by
  classical
  obtain ⟨m, hm⟩ := hz x hx
  have clear (y : R) (hy : y ∈ b) :
      ∃ j : ℕ, OnChart D p (n + j) y (x ^ j * (z x - z y)) := by
    obtain ⟨j, hj⟩ := he x hx y hy
    refine ⟨j, j, ?_⟩
    rw [mul_pow, mul_assoc, mul_left_comm] at hj
    exact hj
  choose! j hj using clear
  let k := max m (b.sup j)
  refine ⟨k, x ^ k * z x, raise_fraction hc hx (le_max_left _ _) hm, fun y hy => ?_⟩
  change OnChart D p (n + k) y (x ^ k * z x - x ^ k * z y)
  rw [← mul_sub]
  have hle : j y ≤ k := (Finset.le_sup (f := j) hy).trans (le_max_right _ _)
  have aux (l : ℕ) (hl : j y ≤ l) : OnChart D p (n + l) y (x ^ l * (z x - z y)) := by
    induction l, hl using Nat.le_induction with
    | base => exact hj y hy
    | succ i _ ih =>
      rw [pow_succ', mul_assoc]
      exact chart_step hd hx ih
  exact aux k hle

def SeparatedFrom (b : Finset R) (C D : Grid K R) (N : ℕ) : Prop :=
  ∀ p n, N ≤ n → ∀ z ∈ C p n, (∀ x ∈ b, OnChart D p n x z) → z ∈ D p n

def PatchesFrom (b : Finset R) (C D : Grid K R) (N : ℕ) : Prop :=
  ∀ p n, N ≤ n → ∀ z : R → R, (∀ x ∈ b, OnChart C p n x (z x)) →
    (∀ x ∈ b, ∀ y ∈ b, OnOverlap D p n x y (z x - z y)) → Represents b C D p n z

theorem projective_patching (hc : Stable a b C) (hd : Stable a b D)
    (hC : C ≤ blocks K a b) (hD : D ≤ C) :
    ∃ N, SeparatedFrom b C D N ∧ PatchesFrom b C D N := by
  classical
  obtain ⟨M, hM⟩ := chart_bound hc hd hC hD
  obtain ⟨N, hN⟩ := syzygy_bound b (Finset.Subset.refl _) hc hd hC hD
    (fun _ hx h => (h hx).elim)
  refine ⟨max M N, fun p n hn => hM p n (by omega), fun p n hn z hz he => ?_⟩
  have step (i : ℕ) (hi : max M N ≤ i) (t : R → R) (_ : True)
      (ht : ∀ x ∈ b, Represents b C D p (i + 1) (x • t)) : Represents b C D p i t := by
    have tv (x : R) (hx : x ∈ b) :
        ∃ v ∈ C p (i + 1), ∀ r ∈ b, OnChart D p (i + 1) r (v - x * t r) := ht x hx
    choose! v hv ev using tv
    have rel (x : R) (hx : x ∈ b) (y : R) (hy : y ∈ b) :
        x * v y - y * v x ∈ D p (i + 2) := by
      refine hM p (i + 2) (by omega) _
        ((C p _).sub_mem (hc.2 x hx p _ _ (hv y hy)) (hc.2 y hy p _ _ (hv x hx)))
        (fun r hr => ?_)
      rw [show x * v y - y * v x = x * (v y - y * t r) - y * (v x - x * t r) by ring]
      exact chart_sub hd hr (chart_step hd hx (ev y hy r hr)) (chart_step hd hy (ev x hx r hr))
    obtain ⟨w, hw, ew⟩ := hN p i (by omega) v hv rel
    refine ⟨w, hw, fun x hx => chart_cancel ?_⟩
    rw [show x * (w - t x) = (v x - x * t x) - (v x - x * w) by ring]
    exact chart_sub hd hx (ev x hx x hx) (chart_of_mem x (ew x hx))
  exact power_descent (P := fun _ (_ : R → R) => True) (fun _ _ _ _ _ => trivial)
    (represents_steps hc hd p) step b (Finset.Subset.refl _) n hn z trivial
    (clears_one hc hd z hz he) (fun _ hx h => (h hx).elim)

end QHD.StacksBridge.Noether
