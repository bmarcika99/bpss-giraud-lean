import QHD.Deformation.VolumeSymbols
import QHD.Deformation.SpecialFibre

/-!
# Relative rank from two-coordinate charts

A chart with denominator s kills all relative three-forms after
multiplication by s³. A cover of the parameter complement then gives
one power of t that works for every volume test. The singular tangent
frame is taken directly on the special fibre A.
-/

noncomputable section

namespace QHD.Deformation

variable {K B A : Type*} [Field K] [CommRing B] [CommRing A] [Algebra K B] [Algebra K A]
    {t s u v : B}

namespace VolumeTest

variable [CharZero K] (T : VolumeTest K t)

theorem repeatLeft (p x y : B) : T.ev p x x y = 0 := by
  have h : (2 : K) * T.ev p x x y = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp (T.skew p x x y)
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

theorem repeatRight (p x y : B) : T.ev p x y y = 0 :=
  (T.cyclic p x y y).trans (T.repeatLeft p y x)

theorem repeatOuter (p x y : B) : T.ev p x y x = 0 :=
  (T.cyclic p x y x).trans (T.repeatRight p y x)

end VolumeTest

theorem DifferentialChart.cube [CharZero K] (h : DifferentialChart K t s u v) :
    s ^ 3 ∈ volumeIdeal K t := by
  intro T p x y z
  have two : ∀ q a b c, (b = u ∨ b = v) → (c = u ∨ c = v) →
      T.ev (q*s) a b c = 0 := by
    intro q a b c hb hc
    obtain ⟨i,j,e⟩ := h.project T a
    rw [e]
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp only [T.repeatLeft,T.repeatRight,T.repeatOuter,add_zero]
  have one : ∀ q a b c, (c = u ∨ c = v) → T.ev (q*s*s) a b c = 0 := by
    intro q a b c hc
    obtain ⟨i,j,e⟩ := h.project T a
    rw [e,T.cyclic _ u b c,T.cyclic _ v b c,mul_right_comm q s i,mul_right_comm q s j,
      two _ _ _ _ hc (.inl rfl),two _ _ _ _ hc (.inr rfl),add_zero]
  obtain ⟨i,j,e⟩ := h.project T x
  rw [show s ^ 3 * p = p*s*s*s by ring,e,T.cyclic _ u y z,T.cyclic _ v y z,
    show p*s*s*i = p*i*s*s by ring, show p*s*s*j = p*j*s*s by ring,
    one _ _ _ _ (.inl rfl),one _ _ _ _ (.inr rfl),add_zero]

/-- D(t) is covered by charts with two relative coordinate differentials.
The membership in the radical only records the covering condition. -/
def DifferentialCover (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t : B) : Prop :=
  t ∈ (Ideal.span {s : B | ∃ u v, DifferentialChart K t s u v}).radical

theorem DifferentialCover.torsion [CharZero K] (h : DifferentialCover K t) :
    ∃ n : ℕ, t ^ n ∈ volumeIdeal K t := by
  have le : Ideal.span {s : B | ∃ u v, DifferentialChart K t s u v} ≤
      (volumeIdeal K t).radical := by
    apply Ideal.span_le.mpr
    rintro s ⟨u,v,hs⟩
    exact ⟨3,hs.cube⟩
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := le hn
  exact ⟨n*m,by rw [pow_mul]; exact hm⟩

/-- Embedding dimension at least three, expressed by a tangent frame
at the singular K-point of the central surface. -/
structure SingularFrame (K A : Type*) [Field K] [CommRing A] [Algebra K A] where
  point : A →ₐ[K] K
  a : TangentVector point 0
  b : TangentVector point 0
  c : TangentVector point 0
  independent : ∃ x y z, volume a b c x y z ≠ 0

variable {π : B →ₐ[K] A}

def SpecialFibre.pullTangent (P : SpecialFibre π t)
    {q : A →ₐ[K] K} (a : TangentVector q 0) : TangentVector (q.comp π) t where
  d := a.d.comp π.toLinearMap
  constants k := by
    change a.d (π (algebraMap K B k)) = 0
    rw [π.commutes,a.constants]
  relative := by
    change a.d (π t) = 0
    rw [P.closed,map_zero]
  leibniz x y := by
    change a.d (π (x*y)) = q (π x) * a.d (π y) + q (π y) * a.d (π x)
    rw [map_mul,a.leibniz]

def SpecialFibre.surfaceRank [CharZero K] (P : SpecialFibre π t)
    (F : SingularFrame K A) (h : DifferentialCover K t) : SurfaceRank K t where
  point := F.point.comp π
  closed := by
    change F.point (π t) = 0
    rw [P.closed,map_zero]
  a := P.pullTangent F.a
  b := P.pullTangent F.b
  c := P.pullTangent F.c
  independent := by
    obtain ⟨x,y,z,hn⟩ := F.independent
    obtain ⟨u,rfl⟩ := P.onto x
    obtain ⟨v,rfl⟩ := P.onto y
    obtain ⟨w,rfl⟩ := P.onto z
    exact ⟨u,v,w,hn⟩
  generic := h.torsion

end QHD.Deformation

#print axioms QHD.Deformation.DifferentialChart.cube
#print axioms QHD.Deformation.DifferentialCover.torsion
#print axioms QHD.Deformation.SpecialFibre.surfaceRank
