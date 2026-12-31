import Mathlib.Tactic.Ring

/-! # Finite differences for the filtration of the diagonal

The first index counts the remaining factors of the Segre space and
the second counts factors of the ideal of the diagonal. Increasing the
second index at fixed total degree moves down the filtration.
-/

namespace QHD.StacksBridge.Noether

set_option maxHeartbeats 650000

def diff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, g, q => g q
  | m + 1, g, q => diff m g (q + 1) - diff m g q

theorem diff_sub (m : ℕ) (g h : ℕ → ℤ) (q : ℕ) :
    diff m (fun j => g j - h j) q = diff m g q - diff m h q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => simp only [diff, ih]; ring

theorem diff_scale (m : ℕ) (c : ℤ) (g : ℕ → ℤ) (q : ℕ) :
    diff m (fun j => c * g j) q = c * diff m g q := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => simp only [diff, ih]; ring

theorem diff_shift (m : ℕ) (g : ℕ → ℤ) (q : ℕ) :
    diff m (fun j => g (j + 1)) q = diff m g (q + 1) := by
  induction m generalizing q with
  | zero => rfl
  | succ m ih => simp only [diff, ih]

theorem diff_more {m N : ℕ} {g : ℕ → ℤ} (h : ∀ q ≥ N, diff m g q = 0)
    (r q : ℕ) (hq : N ≤ q) : diff (m + r) g q = 0 := by
  induction r generalizing q with
  | zero => exact h q hq
  | succ r ih =>
    change diff ((m + r) + 1) g q = 0
    rw [diff, ih (q + 1) (by omega), ih q hq, sub_zero]

/-- Successive dimensions of the graded pieces, starting with the
whole tensor square in filtration degree zero. -/
def layer (f : ℕ → ℕ → ℤ) (p q : ℕ) := f (p + 1) q - f p (q + 1)

/-- The alternating trace, with the sign of its first graded piece
removed. The terminal term at total degree q must be included. -/
def alt (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, q => f 0 q
  | p + 1, q => layer f p q - alt f p (q + 1)

/-- Uniformity in the first index allows one to pass through the
entire filtration, including its last piece. -/
theorem alt_uniform {f : ℕ → ℕ → ℤ} {m N : ℕ}
    (hf : ∀ p q, N ≤ q → diff m (f p) q = 0) :
    ∀ p q, N ≤ q → diff m (alt f p) q = 0 := by
  intro p
  induction p with
  | zero =>
    have e : alt f 0 = f 0 := by funext j; rw [alt]
    rw [e]
    exact hf 0
  | succ p ih =>
    intro q hq
    have e : alt f (p + 1) = fun j =>
        (f (p + 1) j - f p (j + 1)) - alt f p (j + 1) := by
      funext j
      rw [alt, layer]
    rw [e, diff_sub, diff_sub, diff_shift, diff_shift, hf _ _ hq,
      hf p (q + 1) (by omega), ih (q + 1) (by omega), sub_zero, sub_zero]

/-- Six times the Euler polynomial of the symmetric cotangent powers,
twisted by the square of the nth power of the polarization. -/
def row (a k h l b n q : ℤ) : ℤ :=
  6 * (q + 1) * (a + 2 * n^2 * l + (q - 1) * n * b) +
    q * (q + 1) * (q - 1) * k - q * (q + 1) * (q + 2) * h

def prim (a k h l b n q : ℤ) : ℤ :=
  k * (4*q^3 - 6*q^2 - 4*q + 3) + l * (48*n^2*q + 24*n^2) +
    a * (24*q + 12) + b * (24*n*q^2 - 24*n*q - 24*n) +
    h * (-4*q^3 - 6*q^2 + 4*q + 3)

theorem prim_step (a k h l b n q : ℤ) :
    prim a k h l b n q + prim a k h l b n (q + 1) = 8 * row a k h l b n q := by
  unfold prim row
  ring

set_option maxHeartbeats 2400000 in
theorem prim_four (a k h l b : ℤ) (p q : ℕ) :
    diff 4 (fun j : ℕ => prim a k h l b (p + (j : ℤ)) j) q = 0 := by
  simp only [diff, prim, Nat.cast_add, Nat.cast_one]
  ring

theorem alt_error {f : ℕ → ℕ → ℤ} {a k h l b : ℤ}
    (hs : ∃ P, ∀ p : ℕ, P ≤ p →
      2 * alt f p 0 = 2*a + (p : ℤ)^2*l - p*b)
    (hd : ∀ q : ℕ, ∃ P, ∀ p : ℕ, P ≤ p →
      6 * layer f p q = row a k h l b ((p : ℤ) + 1 + q) q)
    (q : ℕ) : ∃ P, ∀ p : ℕ, P ≤ p →
      48 * alt f p q - prim a k h l b ((p : ℤ) + q) q =
        (-1 : ℤ)^q * (36*a - 3*k - 3*h) := by
  induction q with
  | zero =>
    obtain ⟨P, hP⟩ := hs
    refine ⟨P, fun p hp => ?_⟩
    simp only [Nat.cast_zero, pow_zero]
    have e := hP p hp
    calc
      _ = 24 * (2 * alt f p 0) - prim a k h l b ((p : ℤ) + 0) 0 := by ring
      _ = _ := by rw [e]; unfold prim; ring
  | succ q ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := hd q
    refine ⟨max P Q, fun p hp => ?_⟩
    have u := hP (p + 1) (by omega)
    rw [alt, Nat.cast_add, Nat.cast_one] at u
    have v := prim_step a k h l b ((p : ℤ) + 1 + q) q
    rw [← hQ p (by omega)] at v
    rw [Nat.cast_succ, show (p : ℤ) + ((q : ℤ) + 1) = (p : ℤ) + 1 + (q : ℤ) by ring,
      pow_succ, mul_right_comm ((-1 : ℤ)^q) (-1), ← u, mul_neg_one]
    omega

/-- The order of the difference is fixed before the lower bound on
the horizontal degree is chosen. Only finitely many layers are used. -/
theorem alternating_diff {g : ℕ → ℕ → ℤ} {c : ℤ}
    (h : ∀ q, ∃ P, ∀ p : ℕ, P ≤ p → g p q = (-1 : ℤ)^q * c)
    (m q : ℕ) : ∃ P, ∀ p : ℕ, P ≤ p →
      diff m (g p) q = (-2 : ℤ)^m * ((-1 : ℤ)^q * c) := by
  induction m generalizing q with
  | zero => simpa only [diff, pow_zero, one_mul] using h q
  | succ m ih =>
    obtain ⟨P, hP⟩ := ih q
    obtain ⟨Q, hQ⟩ := ih (q + 1)
    refine ⟨max P Q, fun p hp => ?_⟩
    rw [diff, hQ p (by omega), hP p (by omega), pow_succ, pow_succ]
    ring

/-- The only possible error is alternating in the vertical degree.
A uniform finite difference kills the polynomial part and cannot kill
a nonzero alternating constant over the integers. -/
theorem noether_of_layers {f : ℕ → ℕ → ℤ} {a k h l b : ℤ}
    (hf : ∃ m N, ∀ p q, N ≤ q → diff m (f p) q = 0)
    (hs : ∃ P, ∀ p : ℕ, P ≤ p →
      2 * alt f p 0 = 2*a + (p : ℤ)^2*l - p*b)
    (hd : ∀ q : ℕ, ∃ P, ∀ p : ℕ, P ≤ p →
      6 * layer f p q = row a k h l b ((p : ℤ) + 1 + q) q) :
    k + h = 12 * a := by
  obtain ⟨m, N, hm⟩ := hf
  let g (p q : ℕ) := 48 * alt f p q - prim a k h l b ((p : ℤ) + q) q
  obtain ⟨P, hP⟩ := alternating_diff (g := g) (alt_error hs hd) (m + 4) N
  have e := hP P le_rfl
  have v := diff_more (alt_uniform hm P) 4 N le_rfl
  have w := diff_more (N := N) (fun q _ => prim_four a k h l b P q) m N le_rfl
  rw [Nat.add_comm 4 m] at w
  unfold g at e
  rw [diff_sub, diff_scale, v, w, mul_zero, sub_zero] at e
  have t := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (by decide : (-2 : ℤ) ≠ 0))
  have u := (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0))
  omega

/-- The diagonal row with the linear and canonical Euler defects retained. -/
def generalRow (a k h l b c d n q : ℤ) : ℤ :=
  row a k h l b n q + 6 * (q + 1) * n * c + 3 * q * (q + 1) * d

def generalPrim (a k h l b c d n q : ℤ) : ℤ :=
  prim a k h l b n q + (24 * q + 12) * n * c + (12 * q^2 - 6) * d

theorem generalPrim_step (a k h l b c d n q : ℤ) :
    generalPrim a k h l b c d n q + generalPrim a k h l b c d n (q + 1) =
      8 * generalRow a k h l b c d n q := by
  unfold generalPrim generalRow prim row
  ring

set_option maxHeartbeats 3200000 in
theorem generalPrim_four (a k h l b c d : ℤ) (p q : ℕ) :
    diff 4 (fun j : ℕ => generalPrim a k h l b c d (p + (j : ℤ)) j) q = 0 := by
  simp only [diff, generalPrim, prim, Nat.cast_add, Nat.cast_one]
  ring

theorem alt_error_general {f : ℕ → ℕ → ℤ} {a k h l b c d : ℤ}
    (hs : ∃ P, ∀ p : ℕ, P ≤ p →
      2 * alt f p 0 = 2*a + (p : ℤ)^2*l - p*b + p*c)
    (hd : ∀ q : ℕ, ∃ P, ∀ p : ℕ, P ≤ p →
      6 * layer f p q = generalRow a k h l b c d ((p : ℤ) + 1 + q) q)
    (q : ℕ) : ∃ P, ∀ p : ℕ, P ≤ p →
      48 * alt f p q - generalPrim a k h l b c d ((p : ℤ) + q) q =
        (-1 : ℤ)^q * (36*a - 3*k - 3*h + 12*((p : ℤ)+q)*c + 6*d) := by
  induction q with
  | zero =>
    obtain ⟨P, hP⟩ := hs
    refine ⟨P, fun p hp => ?_⟩
    simp only [Nat.cast_zero, pow_zero]
    calc
      _ = 24 * (2 * alt f p 0) - generalPrim a k h l b c d ((p : ℤ) + 0) 0 := by ring
      _ = _ := by rw [hP p hp]; unfold generalPrim prim; ring
  | succ q ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ⟩ := hd q
    refine ⟨max P Q, fun p hp => ?_⟩
    have u := hP (p + 1) (by omega)
    rw [alt, Nat.cast_add, Nat.cast_one] at u
    have v := generalPrim_step a k h l b c d ((p : ℤ) + 1 + q) q
    rw [← hQ p (by omega)] at v
    rw [Nat.cast_succ, show (p : ℤ) + ((q : ℤ) + 1) = (p : ℤ) + 1 + (q : ℤ) by ring,
      pow_succ, mul_right_comm ((-1 : ℤ)^q) (-1), ← u, mul_neg_one]
    omega

/-- A horizontal difference kills the constant part of the alternating
error. A sufficiently high vertical difference then forces its slope
and its constant term to vanish, without a Serre duality input. -/
theorem noether_of_layers_general {f : ℕ → ℕ → ℤ} {a k h l b c d : ℤ}
    (hf : ∃ m N, ∀ p q, N ≤ q → diff m (f p) q = 0)
    (hs : ∃ P, ∀ p : ℕ, P ≤ p →
      2 * alt f p 0 = 2*a + (p : ℤ)^2*l - p*b + p*c)
    (hd : ∀ q : ℕ, ∃ P, ∀ p : ℕ, P ≤ p →
      6 * layer f p q = generalRow a k h l b c d ((p : ℤ) + 1 + q) q) :
    c = 0 ∧ k + h = 12*a + 2*d := by
  obtain ⟨m, N, hm⟩ := hf
  let g (p q : ℕ) := 48 * alt f p q - generalPrim a k h l b c d ((p : ℤ) + q) q
  have hz (p : ℕ) : diff (m + 4) (g p) N = 0 := by
    have v := diff_more (alt_uniform hm p) 4 N le_rfl
    have w := diff_more (N := N) (fun q _ => generalPrim_four a k h l b c d p q) m N le_rfl
    rw [Nat.add_comm 4 m] at w
    unfold g
    rw [diff_sub, diff_scale, v, w, mul_zero, sub_zero]
  have he (q : ℕ) : ∃ P, ∀ p : ℕ, P ≤ p → g p q =
      (-1 : ℤ)^q * (36*a - 3*k - 3*h + 12*((p : ℤ)+q)*c + 6*d) :=
    alt_error_general hs hd q
  have hdif (q : ℕ) : ∃ P, ∀ p : ℕ, P ≤ p →
      g (p+1) q - g p q = (-1 : ℤ)^q * (12*c) := by
    obtain ⟨P, hP⟩ := he q
    refine ⟨P, fun p hp => ?_⟩
    rw [hP (p+1) (by omega), hP p hp, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨P, hP⟩ := alternating_diff hdif (m + 4) N
  have e := hP P le_rfl
  rw [diff_sub, hz (P+1), hz P, sub_zero] at e
  have t := (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (by decide : (-2 : ℤ) ≠ 0))
  have u := (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0))
  have hc : c = 0 := by omega
  have he' (q : ℕ) : ∃ P, ∀ p : ℕ, P ≤ p →
      g p q = (-1 : ℤ)^q * (36*a - 3*k - 3*h + 6*d) := by
    obtain ⟨P, hP⟩ := he q
    refine ⟨P, fun p hp => ?_⟩
    simpa only [hc, mul_zero, add_zero] using hP p hp
  obtain ⟨P', hP'⟩ := alternating_diff he' (m + 4) N
  have e' := hP' P' le_rfl
  rw [hz P'] at e'
  have t' := (mul_eq_zero.mp e'.symm).resolve_left (pow_ne_zero _ (by decide : (-2 : ℤ) ≠ 0))
  have u' := (mul_eq_zero.mp t').resolve_left (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0))
  exact ⟨hc, by omega⟩

end QHD.StacksBridge.Noether
