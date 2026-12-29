import QHD.Log.CartierOrders

/-! # Testing a finite projective module in the rational frame

Columns are sections and rows are the dual sections of a finite splitting.
The local input is a pair of integral change-of-frame matrices in degree
zero. This also handles a nonfree projective module. No extension principle
for vector-valued rational sections is assumed. -/

noncomputable section

namespace QHD.Log.Places
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {A : Atlas P a} {U : Places A} {R : Type u} [CommRing R] {j : R →+* H}
    {V : Type w} [AddCommGroup V] [Module H V]
    {M : Type u} [AddCommGroup M] [Module R M]

structure DualFrame (U : Places A) (j : R →+* H) (r : Rows P V) (e : M →+ V) where
  scalars : ∀ (s : R) x, e (s • x) = j s • e x
  size : ℕ
  col : Fin size → M
  row : Fin size → (V →ₗ[H] H)
  pairing : ∀ t x, ∃ s : R, j s = row t (e x)
  expand : ∀ y : V, ∑ t, row t y • e (col t) = y
  forward : ∀ (p : U.Point) b t, r (U.chart p) b (e (col t)) ∈ (U.chart p).R
  backward : ∀ (p : U.Point) t, ∃ a b : H, a ∈ (U.chart p).R ∧ b ∈ (U.chart p).R ∧
    ∀ y, row t y = a * r (U.chart p) true y + b * r (U.chart p) false y

namespace DualFrame

variable {r : Rows P V} {e : M →+ V} (d : U.DualFrame j r e)
    {D : ICycle ι} {I : Ideal R}

include d

/-- A dual coefficient of an element of IM belongs to I. -/
theorem coefficient (x : M) (hx : x ∈ I • (⊤ : Submodule R M)) (t : Fin d.size) :
    ∃ s ∈ I, j s = d.row t (e x) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha m _
    obtain ⟨b,hb⟩ := d.pairing t m
    refine ⟨a * b,Ideal.mul_mem_right b I ha,?_⟩
    rw [d.scalars,map_smul,smul_eq_mul,map_mul,hb]
  · rintro a b ⟨s,hs,es⟩ ⟨t',ht,et⟩
    exact ⟨s+t',I.add_mem hs ht,by rw [map_add,es,et,map_add,map_add]⟩

theorem image_iff (h : U.Computes j D I) (y : V) :
    (∃ x ∈ I • (⊤ : Submodule R M), e x = y) ↔ U.fits r D y := by
  constructor
  · rintro ⟨x,hx,rfl⟩ p b
    have hc (t : Fin d.size) := (h _).mp (d.coefficient x hx t) p
    have he := congrArg (r (U.chart p) b) (d.expand (e x))
    rw [← he,map_sum,Finset.mul_sum]
    refine Subalgebra.sum_mem _ fun t _ => ?_
    rw [map_smul,smul_eq_mul,← mul_assoc]
    exact (U.chart p).R.mul_mem (hc t) (d.forward p b t)
  · intro hy
    have pieces (t : Fin d.size) : ∃ s ∈ I, j s = d.row t y := by
      apply (h _).mpr
      intro p
      obtain ⟨a,b,ha,hb,hrow⟩ := d.backward p t
      rw [hrow,mul_add,mul_left_comm _ a,mul_left_comm _ b]
      exact (U.chart p).R.add_mem ((U.chart p).R.mul_mem ha (hy p true))
        ((U.chart p).R.mul_mem hb (hy p false))
    choose s hs es using pieces
    refine ⟨∑ t, s t • d.col t,?_,?_⟩
    · exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem_smul (hs t) (Submodule.mem_top : d.col t ∈ (⊤ : Submodule R M))
    · rw [map_sum]
      simp only [d.scalars,es]
      exact d.expand y

end DualFrame
end QHD.Log.Places

#print axioms QHD.Log.Places.DualFrame.coefficient
#print axioms QHD.Log.Places.DualFrame.image_iff
