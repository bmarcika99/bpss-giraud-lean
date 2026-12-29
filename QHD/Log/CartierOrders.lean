import QHD.Log.LocalFrames

/-! # From scalar regularity to orders of arbitrary effective cycles

A finite expression of 1 in I I⁻¹ suffices. The ideal of a component need
not have a single generator on the entire affine. The inverse coefficients
are rational functions, so the descent works also for a candidate section
whose regularity has yet to be proved. -/

noncomputable section

namespace QHD.Log.Places
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {A : Atlas P a} {U : Places A} {R : Type u} [CommRing R] {j : R →+* H}

structure ScalarTest (U : Places A) (j : R →+* H) : Prop where
  regular : ∀ x : R, ∀ p : U.Point, j x ∈ (U.chart p).R
  descend : ∀ y : H, (∀ p : U.Point, y ∈ (U.chart p).R) → ∃ x, j x = y

/-- Cartier data at a single component. At all other places the factor
is 1, so the inverse coefficients have no other poles on this open. -/
structure Cartier (U : Places A) (j : R →+* H) (i : ι) (I : Ideal R) where
  size : ℕ
  gen : Fin size → R
  dual : Fin size → H
  mem : ∀ t, gen t ∈ I
  unit : ∑ t, j (gen t) * dual t = 1
  vanishing : ∀ x ∈ I, ∀ p : U.Point,
    U.factor (basisCycle i) p * j x ∈ (U.chart p).R
  poles : ∀ t, ∀ p : U.Point,
    (U.factor (basisCycle i) p)⁻¹ * dual t ∈ (U.chart p).R

def Computes (U : Places A) (j : R →+* H) (D : ICycle ι) (I : Ideal R) : Prop :=
  ∀ y : H, (∃ x ∈ I, j x = y) ↔
    ∀ p : U.Point, U.factor D p * y ∈ (U.chart p).R

theorem ScalarTest.zero (s : U.ScalarTest j) : U.Computes j 0 ⊤ := by
  intro y
  simp only [factor_zero,one_mul]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact s.regular x
  · intro h
    obtain ⟨x,hx⟩ := s.descend y h
    exact ⟨x,Submodule.mem_top,hx⟩

theorem Cartier.step {D : ICycle ι} {i : ι} {I J : Ideal R}
    (c : U.Cartier j i I) (h : U.Computes j D J) :
    U.Computes j (bump D i) (I * J) := by
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩ p
    rw [factor_step]
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs
      rw [map_mul,mul_mul_mul_comm]
      exact (U.chart p).R.mul_mem (c.vanishing r hr p)
        ((h _).mp ⟨s,hs,rfl⟩ p)
    · intro r s hr hs
      rw [map_add,mul_add]
      exact (U.chart p).R.add_mem hr hs
  · intro hy
    have pieces (t : Fin c.size) : ∃ r ∈ J, j r = c.dual t * y := by
      apply (h _).mpr
      intro p
      have m := (U.chart p).R.mul_mem (c.poles t p) (hy p)
      rw [factor_step,mul_assoc (U.factor (basisCycle i) p),mul_mul_mul_comm,
        inv_mul_cancel₀ (U.factor_ne (basisCycle i) p),one_mul] at m
      rw [mul_left_comm]
      exact m
    choose r hr er using pieces
    refine ⟨∑ t, c.gen t * r t,?_,?_⟩
    · exact Submodule.sum_mem _ fun t _ => Submodule.mul_mem_mul (c.mem t) (hr t)
    · rw [map_sum]
      simp only [map_mul,er,← mul_assoc,← Finset.sum_mul,c.unit,one_mul]

/-- It is enough to know the unit ideal and the individual Cartier steps. -/
theorem ScalarTest.cycles [Fintype ι] (s : U.ScalarTest j)
    (I : ICycle ι → Ideal R) (single : ι → Ideal R)
    (start : I 0 = ⊤)
    (step : ∀ D i, 0 ≤ D → I (bump D i) = single i * I D)
    (c : ∀ i, U.Cartier j i (single i)) (D : ICycle ι) (hD : 0 ≤ D) :
    U.Computes j D (I D) := by
  refine induction_by_bumps (fun B => U.Computes j B (I B)) ?_ ?_ D hD
  · rw [start]
    exact s.zero
  · intro B i hB ih
    rw [step B i hB]
    exact (c i).step ih

end QHD.Log.Places

#print axioms QHD.Log.Places.Cartier.step
#print axioms QHD.Log.Places.ScalarTest.cycles
