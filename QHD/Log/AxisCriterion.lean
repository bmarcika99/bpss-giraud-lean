import QHD.Log.AxisPoints
import QHD.Log.PrimitiveMinors
import QHD.Algebra.ForestGauge

/-! # The Jacobian criterion along polynomial axes

Modulo a branch equation every two-row minor is a multiple of the
minor of the equation and a lift of the polynomial variable. A second
equation of degree at most one with a zero on the branch has nonzero
constant derivative, provided it does not vanish identically there.
-/

noncomputable section

universe u v w

namespace QHD.Log
open QHD.Numerical Divisorial

set_option maxHeartbeats 1000000

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R] {x : R}

namespace AffineAxis

variable (L : AffineAxis K x) {p : Ideal R}

private theorem transfer (hx : x ∈ p) {s t : R} (e : L.proj s = L.proj t) (ht : t ∈ p) :
    s ∈ p := by
  obtain ⟨r, hr⟩ := (L.kernel (s-t)).mp (by rw [map_sub, e, sub_self])
  rw [sub_eq_iff_eq_add.mp hr]
  exact p.add_mem (p.mul_mem_right _ hx) ht

/-- A nonzero minor at the given prime can use the prescribed branch coordinates. -/
theorem coordinate_minor (hx : x ∈ p) (v w : Derivation K R R) (a b : R)
    (h : det v w a b ∉ p) : det v w x L.z ∉ p := by
  obtain ⟨c, hc⟩ := L.chain_error a
  obtain ⟨d, hd⟩ := L.chain_error b
  obtain ⟨r, hr⟩ := L.onto (c * (L.proj b).derivative - d * (L.proj a).derivative)
  intro he
  apply h
  refine L.transfer hx ?_ (p.mul_mem_left r he)
  unfold det
  simp only [map_sub, map_mul, hc, hd, hr]
  ring

/-- At a common zero a nonzero restriction of degree at most one has
degree one. In particular every actual intersection gives an edge. -/
theorem slope {y : R} {n : ℤ} (hx : x ∈ p) (hy : y ∈ p) (hp : p ≠ ⊤)
    (hn : n ≤ 1) (h : AtInfinity n (L.proj y)) (hne : L.proj y ≠ 0) :
    n = 1 ∧ ∃ c : K, c ≠ 0 ∧ (L.proj y).derivative = Polynomial.C c := by
  have shape : L.proj y = Polynomial.C ((L.proj y).coeff 0) +
      Polynomial.X * Polynomial.C ((L.proj y).coeff 1) := by
    apply Polynomial.ext
    intro k
    match k with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_X_mul]
    | k+2 =>
      rw [h.coeff_zero (k+2) (by omega), Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_of_ne_zero (by omega), Polynomial.coeff_C_of_ne_zero (by omega),
        add_zero]
  have hc : (L.proj y).coeff 1 ≠ 0 := by
    intro he
    simp only [he, map_zero (Polynomial.C : K →+* Polynomial K), mul_zero, add_zero] at shape
    have hu : (L.proj y).coeff 0 ≠ 0 := by
      intro hz
      exact hne (shape.trans ((congrArg (Polynomial.C : K →+* Polynomial K) hz).trans
        (map_zero (Polynomial.C : K →+* Polynomial K))))
    have hm : algebraMap K R ((L.proj y).coeff 0) ∈ p :=
      L.transfer hx ((L.proj.commutes ((L.proj y).coeff 0)).trans shape.symm) hy
    exact hp (p.eq_top_of_isUnit_mem hm ((isUnit_iff_ne_zero.mpr hu).map (algebraMap K R)))
  refine ⟨le_antisymm hn (le_of_not_gt (fun e => hc (h.coeff_zero 1 (by omega)))), _, hc, ?_⟩
  conv => lhs; rw [shape]
  simp [Polynomial.derivative_mul]

theorem crossing_minor {y : R} (hx : x ∈ p) (v w : Derivation K R R)
    (h : det v w x L.z ∉ p) {c : K} (hc : c ≠ 0)
    (e : (L.proj y).derivative = Polynomial.C c) : det v w x y ∉ p := by
  obtain ⟨d, hd⟩ := L.chain_error y
  intro he
  apply h
  have hu := (isUnit_iff_ne_zero.mpr hc).map (algebraMap K R)
  apply (Ideal.unit_mul_mem_iff_mem p hu).mp
  refine L.transfer hx ?_ he
  unfold det
  simp only [map_mul, map_sub, hd, e, show L.proj (algebraMap K R c) = Polynomial.C c from
    L.proj.commutes c]
  ring

end AffineAxis

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {T N : Type w}
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]

theorem AffineNormal.transverse_of_axes (D : AffineNormal ι K R T N)
    (M : Intersection ι) (forest : QHD.Algebra.LeafPeelable M.Adjacent)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (axes : ∀ i, AffineAxis K (D.x i))
    (bounds : ∀ i j, i ≠ j → (axes i).proj (D.x j) ≠ 0 ∧
      AtInfinity (M.entry i j) ((axes i).proj (D.x j)))
    (onto : Function.Surjective D.fields)
    (minor : ∀ p : Ideal R, p ≠ ⊤ → ∃ (v w : Derivation K R R) (a b : R), det v w a b ∉ p) :
    D.Transverse := by
  have meet (p : Ideal R) (hp : p.IsMaximal) (i j : ι) (ne : i ≠ j)
      (hi : D.x i ∈ p) (hj : D.x j ∈ p) :
      M.Adjacent i j ∧ ∃ c : K, c ≠ 0 ∧
        ((axes i).proj (D.x j)).derivative = Polynomial.C c := by
    have le : M.entry i j ≤ 1 := by
      by_cases pos : 0 < M.entry i j
      · exact le_of_eq (by simpa only [Intersection.offWeight, if_neg ne] using simple i j ⟨ne,pos⟩)
      · omega
    obtain ⟨nz, h⟩ := bounds i j ne
    obtain ⟨e, d⟩ := (axes i).slope hi hj hp.isPrime.ne_top le h nz
    exact ⟨⟨ne, by omega⟩, d⟩
  constructor
  · intro p hp i hi _
    obtain ⟨v, w, a, b, h⟩ := minor p hp.isPrime.ne_top
    have hz := (axes i).coordinate_minor hi v w a b h
    obtain ⟨u, rfl⟩ := onto v
    obtain ⟨z, rfl⟩ := onto w
    by_cases he : D.jacobian u i ∈ p
    · exact ⟨z, fun hs => hz (p.sub_mem (p.mul_mem_right _ he) (p.mul_mem_right _ hs))⟩
    · exact ⟨u, he⟩
  · intro p hp i j ne hi hj
    obtain ⟨_, c, hc, e⟩ := meet p hp i j ne.symm hi hj
    obtain ⟨v, w, a, b, h⟩ := minor p hp.isPrime.ne_top
    have hz := (axes i).coordinate_minor hi v w a b h
    obtain ⟨u, rfl⟩ := onto v
    obtain ⟨z, rfl⟩ := onto w
    exact ⟨u, z, (axes i).crossing_minor (y := D.x j) hi (D.fields u) (D.fields z) hz hc e⟩
  · intro p hp i j ne hi hj k hk
    by_contra! h
    have hij := (meet p hp i j ne.symm hi hj).1
    have hik := (meet p hp i k h.1.symm hi hk).1
    have hjk := (meet p hp j k h.2.symm hj hk).1
    obtain ⟨a, ha, leaf⟩ := forest {i,j,k} ⟨i, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact h.2 (leaf k (by simp) j (by simp) hik hij)
    · exact h.1 (leaf k (by simp) i (by simp) hjk (M.adjacent_symm hij))
    · exact ne (leaf j (by simp) i (by simp) (M.adjacent_symm hjk) (M.adjacent_symm hik))

end QHD.Log

#print axioms QHD.Log.AffineAxis.coordinate_minor
#print axioms QHD.Log.AffineAxis.slope
#print axioms QHD.Log.AffineAxis.crossing_minor
#print axioms QHD.Log.AffineNormal.transverse_of_axes
