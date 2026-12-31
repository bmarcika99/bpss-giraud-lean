import Mathlib

/-!
For a relative surface the third exterior power of relative differentials
is supported on the nonsmooth locus. We describe its dual by the relations
on the symbols p dx ∧ dy ∧ dz. This lets us prove stability of the
annihilator directly, without assuming that a derivation preserves an ideal.

The geometric inputs are a tangent frame at a rational point and uniform
parameter torsion for the relative volume symbols. The latter is where
one needs generic smoothness of relative dimension two and finiteness.
-/

noncomputable section

namespace QHD.Deformation

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- A functional on relative alternating three-forms, in generators
and relations. The equation for d(t) is part of relativity. -/
structure VolumeTest (K : Type*) [Field K] {R : Type*} [CommRing R]
    [Algebra K R] (t : R) where
  ev : R → R → R → R → K
  addP : ∀ a b x y z, ev (a + b) x y z = ev a x y z + ev b x y z
  scale : ∀ (c : K) p x y z, ev (c • p) x y z = c * ev p x y z
  addX : ∀ p a b y z, ev p (a + b) y z = ev p a y z + ev p b y z
  constants : ∀ p c y z, ev p (algebraMap K R c) y z = 0
  relative : ∀ p y z, ev p t y z = 0
  product : ∀ p a b y z, ev p (a * b) y z = ev (p * a) b y z + ev (p * b) a y z
  skew : ∀ p x y z, ev p x y z = -ev p y x z
  cyclic : ∀ p x y z, ev p x y z = ev p y z x

variable {t : R}

theorem VolumeTest.zeroP (T : VolumeTest K t) (x y z : R) :
    T.ev 0 x y z = 0 := by
  simpa using T.scale 0 1 x y z

/-- Precomposition by the Lie derivative, with the coefficient term
included. No action of R on the value field K is needed. -/
def VolumeTest.lie (T : VolumeTest K t) (D : Derivation K R R) (dt : D t = 1) :
    VolumeTest K t where
  ev p x y z := T.ev (D p) x y z + T.ev p (D x) y z +
    T.ev p x (D y) z + T.ev p x y (D z)
  addP := by
    intro a b x y z
    simp only [map_add, T.addP]
    abel
  scale := by
    intro c p x y z
    simp only [Derivation.map_smul, T.scale, mul_add]
  addX := by
    intro p a b y z
    simp only [map_add, T.addX]
    abel
  constants := by
    intro p c y z
    have hz : T.ev p 0 y z = 0 := by simpa using T.constants p 0 y z
    simp only [T.constants, Derivation.map_algebraMap, hz, add_zero]
  relative := by
    intro p y z
    have ho : T.ev p 1 y z = 0 := by simpa using T.constants p 1 y z
    simp only [T.relative, dt, ho, add_zero]
  product := by
    intro p a b y z
    simp only [Derivation.leibniz, smul_eq_mul, T.addP, T.addX, T.product,
      mul_comm a (D p), mul_comm b (D p)]
    abel
  skew := by
    intro p x y z
    rw [T.skew (D p) x y z, T.skew p (D x) y z, T.skew p x (D y) z, T.skew p x y (D z)]
    abel
  cyclic := by
    intro p x y z
    rw [T.cyclic (D p) x y z, T.cyclic p (D x) y z,
      T.cyclic p x (D y) z, T.cyclic p x y (D z)]
    abel

/-- The annihilator, tested against all coefficient multiples. -/
def volumeIdeal (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (t : R) : Ideal R where
  carrier := {u | ∀ (T : VolumeTest K t) (p x y z : R), T.ev (u * p) x y z = 0}
  zero_mem' := by
    intro T p x y z
    rw [zero_mul, T.zeroP]
  add_mem' := by
    intro a b ha hb T p x y z
    rw [add_mul, T.addP, ha T, hb T, add_zero]
  smul_mem' := by
    intro a b hb T p x y z
    change T.ev (a * b * p) x y z = 0
    rw [mul_comm a b, mul_assoc]
    exact hb T _ _ _ _

theorem volumeIdeal_stable (D : Derivation K R R) (dt : D t = 1) :
    ∀ u ∈ volumeIdeal K t, D u ∈ volumeIdeal K t := by
  intro u hu T p x y z
  change ∀ (T : VolumeTest K t) (p x y z : R), T.ev (u * p) x y z = 0 at hu
  have h := hu (T.lie D dt) p x y z
  change T.ev (D (u * p)) x y z + T.ev (u * p) (D x) y z +
    T.ev (u * p) x (D y) z + T.ev (u * p) x y (D z) = 0 at h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, T.addP, mul_comm p (D u)] at h
  simpa only [hu T, zero_add, add_zero] using h

/-- A relative tangent vector at a K-rational point. -/
structure TangentVector (π : R →ₐ[K] K) (t : R) where
  d : R →ₗ[K] K
  constants : ∀ c, d (algebraMap K R c) = 0
  relative : d t = 0
  leibniz : ∀ a b, d (a * b) = π a * d b + π b * d a

variable {π : R →ₐ[K] K}

def volume (a b c : TangentVector π t) (x y z : R) : K :=
  a.d x * (b.d y * c.d z - b.d z * c.d y) -
  b.d x * (a.d y * c.d z - a.d z * c.d y) +
  c.d x * (a.d y * b.d z - a.d z * b.d y)

def tangentTest (a b c : TangentVector π t) : VolumeTest K t where
  ev p x y z := π p * volume a b c x y z
  addP := by intros; rw [map_add, add_mul]
  scale := by
    intro k p x y z
    have h : π (k • p) = k * π p := by
      rw [Algebra.smul_def, map_mul, π.commutes] <;> rfl
    rw [h, mul_assoc]
  addX := by
    intros
    simp only [volume, map_add]
    ring
  constants := by
    intros
    simp [volume, a.constants, b.constants, c.constants]
  relative := by
    intros
    simp [volume, a.relative, b.relative, c.relative]
  product := by
    intros
    simp only [volume, a.leibniz, b.leibniz, c.leibniz, map_mul]
    ring
  skew := by intros; unfold volume; ring
  cyclic := by intros; unfold volume; ring

/-- Singularity at the closed point and a uniform generic rank bound.
The exponent need not be the same as for the Jacobian cokernel. -/
structure SurfaceRank (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (t : R) where
  point : R →ₐ[K] K
  closed : point t = 0
  a : TangentVector point t
  b : TangentVector point t
  c : TangentVector point t
  independent : ∃ x y z, volume a b c x y z ≠ 0
  generic : ∃ n : ℕ, t ^ n ∈ volumeIdeal K t

theorem SurfaceRank.proper (H : SurfaceRank K t) : volumeIdeal K t ≠ ⊤ := by
  intro he
  have h : (1 : R) ∈ volumeIdeal K t := (Ideal.eq_top_iff_one _).mp he
  obtain ⟨x,y,z,hn⟩ := H.independent
  have hh := h (tangentTest H.a H.b H.c) 1 x y z
  exact hn (by simpa [tangentTest] using hh)

end QHD.Deformation

#print axioms QHD.Deformation.VolumeTest.lie
#print axioms QHD.Deformation.volumeIdeal_stable
#print axioms QHD.Deformation.SurfaceRank.proper
