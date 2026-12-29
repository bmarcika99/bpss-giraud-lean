import QHD.Log.AffineFlags

/-! # The three rational frames on one open

Only the untwisted matrices enter. An effective cycle changes both rows by
the same scalar. For rank one we repeat the single row. -/

noncomputable section

namespace QHD.Log
open QHD.Numerical

universe u v w
variable {ι : Type v} [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {V : Type w} [AddCommGroup V] [Module H V]

structure Places (A : Atlas P a) where
  meets : ι → Prop
  other : Set (Chart P)
  ordinary : other ⊆ A.ordinary

namespace Places
variable {A : Atlas P a} (U : Places A)

abbrev Point := {i // U.meets i} ⊕ {C // C ∈ U.other}

def chart : U.Point → Chart P
  | .inl i => (A.branch i.val).chart
  | .inr C => C.val

def order (D : ICycle ι) : U.Point → ℤ
  | .inl i => D i.val
  | .inr _ => 0

def factor (D : ICycle ι) (p : U.Point) : H := ((U.chart p).x ^ U.order D p)⁻¹

theorem factor_zero (p : U.Point) : U.factor 0 p = 1 := by
  cases p <;> simp [factor,order]

theorem factor_ne (D : ICycle ι) (p : U.Point) : U.factor D p ≠ 0 :=
  inv_ne_zero (zpow_ne_zero _ (U.chart p).hx)

theorem factor_step (D : ICycle ι) (i : ι) (p : U.Point) :
    U.factor (bump D i) p = U.factor (basisCycle i) p * U.factor D p := by
  have h : U.order (bump D i) p = U.order D p + U.order (basisCycle i) p := by
    cases p <;> simp only [order,bump,basisCycle,add_zero]
  unfold factor
  rw [h,zpow_add₀ (U.chart p).hx,mul_inv_rev]

end Places

/-- Two rows of a rational matrix, indexed by true and false. -/
abbrev Rows (P : Plane K H) (V : Type w) [AddCommGroup V] [Module H V] :=
  Chart P → Bool → (V →ₗ[H] H)

namespace Rows

def line (P : Plane K H) : Rows P H :=
  fun C _ => C.toFrame.scale 0 • LinearMap.id

def fields (P : Plane K H) : Rows P (H × H) :=
  fun C b =>
    let Z := if b then C.X else C.Y
    C.toFrame.scale 0 •
      (Z P.ξ • LinearMap.fst H H H + Z P.η • LinearMap.snd H H H)

def volume (P : Plane K H) : Rows P H :=
  fun C _ => C.toFrame.scale 0 •
    ((C.X P.ξ * C.Y P.η - C.X P.η * C.Y P.ξ) • LinearMap.id)

def test (r : Rows P V) (C : Chart P) (k : ℤ) (y : V) : Prop :=
  ∀ b, (C.x ^ k)⁻¹ * r C b y ∈ C.R

private theorem scale (C : Chart P) (k : ℤ) (z : H) :
    (C.x ^ k)⁻¹ * (C.toFrame.scale 0 * z) = C.toFrame.scale k * z := by
  simp only [Frame.scale,zpow_zero,inv_one,mul_one]
  ring

theorem line_test (C : Chart P) (k : ℤ) (z : H) :
    test (line P) C k z ↔ C.scalar k z ∈ C.R := by
  change (∀ _ : Bool, (C.x ^ k)⁻¹ * (C.toFrame.scale 0 * z) ∈ C.R) ↔ _
  rw [scale]
  exact ⟨fun h => h true,fun h _ => h⟩

theorem fields_test (C : Chart P) (k : ℤ) (y : H × H) :
    test (fields P) C k y ↔ C.regular k y := by
  have h (Z : Derivation K H H) := scale C k (Chart.coeff P Z y)
  constructor
  · intro t
    have ht := t true
    have hf := t false
    change (C.x ^ k)⁻¹ * (C.toFrame.scale 0 * Chart.coeff P C.X y) ∈ C.R at ht
    change (C.x ^ k)⁻¹ * (C.toFrame.scale 0 * Chart.coeff P C.Y y) ∈ C.R at hf
    rw [h C.X] at ht
    rw [h C.Y] at hf
    exact ⟨ht,hf⟩
  · intro t b
    cases b
    · change (C.x ^ k)⁻¹ * (C.toFrame.scale 0 * Chart.coeff P C.Y y) ∈ C.R
      rw [h]
      exact t.2
    · change (C.x ^ k)⁻¹ * (C.toFrame.scale 0 * Chart.coeff P C.X y) ∈ C.R
      rw [h]
      exact t.1

theorem volume_test (C : Chart P) (k : ℤ) (z : H) :
    test (volume P) C k z ↔ C.top k z ∈ C.R := by
  change (∀ _ : Bool, (C.x ^ k)⁻¹ * (C.toFrame.scale 0 *
    ((C.X P.ξ * C.Y P.η - C.X P.η * C.Y P.ξ) * z)) ∈ C.R) ↔ _
  rw [scale]
  exact ⟨fun h => h true,fun h _ => h⟩

end Rows

namespace Places
variable {A : Atlas P a} (U : Places A)

def fits (r : Rows P V) (D : ICycle ι) (y : V) : Prop :=
  ∀ p : U.Point, ∀ b, U.factor D p * r (U.chart p) b y ∈ (U.chart p).R

theorem fits_iff (r : Rows P V) (D : ICycle ι) (y : V) :
    U.fits r D y ↔
      (∀ i, U.meets i → Rows.test r (A.branch i).chart (D i) y) ∧
      (∀ C ∈ U.other, Rows.test r C 0 y) := by
  constructor
  · intro h
    exact ⟨fun i hi => h (.inl ⟨i,hi⟩),fun C hC => h (.inr ⟨C,hC⟩)⟩
  · rintro ⟨h,g⟩ (i|C)
    · exact h i.val i.property
    · exact g C.val C.property

end Places
end QHD.Log

#print axioms QHD.Log.Places.factor_step
#print axioms QHD.Log.Rows.fields_test
#print axioms QHD.Log.Places.fits_iff
