import QHD.Deformation.RelativeVolume
import QHD.Deformation.AmbientDescent

/-! A one-parameter presentation of the derivation-lifting defect.

U is the space of ambient relative vector fields, V the conormal dual,
and J the relative Jacobian. A field x represents a central derivation
precisely when Jx is divisible by t. We work with pairs (x,y) satisfying
Jx = ty. The two projections give the central class modulo liftable
derivations and a t-torsion class modulo J. The ambient descent,
stability and positivity are proved here for the indicated presentation.
The geometric construction of the presentation remains an input. -/

noncomputable section

namespace QHD.Deformation

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- A horizontal derivation cannot preserve a proper ideal containing
a power of the parameter. -/
theorem no_horizontal_derivation [CharZero K] (t : R) (I : Ideal R) (proper : I ≠ ⊤)
    (power : ∃ n : ℕ, t ^ n ∈ I) (D : Derivation K R R) (horizontal : D t = 1)
    (stable : ∀ x ∈ I, D x ∈ I) : False := by
  have aux : ∀ n : ℕ, t ^ n ∈ I → (1 : R) ∈ I := by
    intro n
    induction n with
    | zero =>
      intro h
      simpa only [pow_zero] using h
    | succ n ih =>
      intro h
      have hh := stable _ h
      have hm : ((↑(n+1 : ℕ)) : K) • (t ^ n) ∈ I := by
        rw [Nat.cast_smul_eq_nsmul]
        simpa only [Derivation.leibniz_pow, horizontal, Nat.add_sub_cancel,
          smul_eq_mul, mul_one] using hh
      have hn : (↑(n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have he : ((↑(n+1 : ℕ) : K)⁻¹) • ((↑(n+1 : ℕ) : K) • t ^ n) ∈ I := by
        simpa only [Algebra.smul_def] using
          (I.mul_mem_left (algebraMap K R ((↑(n+1 : ℕ) : K)⁻¹)) hm)
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at he
      exact ih he
  obtain ⟨n,hn⟩ := power
  exact proper ((Ideal.eq_top_iff_one I).mpr (aux n hn))

variable {U V : Type*} [AddCommGroup U] [Module K U] [Module R U] [SMulCommClass K R U]
  [AddCommGroup V] [Module K V] [Module R V] [SMulCommClass K R V]

def parameter (K : Type*) [Field K] (t : R) (U : Type*) [AddCommGroup U] [Module K U]
    [Module R U] [SMulCommClass K R U] : U →ₗ[K] U where
  toFun x := t • x
  map_add' x y := smul_add _ _ _
  map_smul' c x := (smul_comm c t x).symm

variable (t : R) (J : U →ₗ[K] V)

/-- The graph of the equation Jx = ty. -/
def solutions : Submodule K (U × V) :=
  LinearMap.ker ((J.comp (LinearMap.fst K U V)) -
    (parameter K t V).comp (LinearMap.snd K U V))

theorem mem_solutions (x : U) (y : V) :
    (x,y) ∈ solutions t J ↔ J x = t • y := by
  unfold solutions
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] <;> rfl

def liftable : Submodule K U := LinearMap.ker J ⊔ LinearMap.range (parameter K t U)

/-- Projection to the central class, divided by the images of ker J and tU. -/
def central : solutions t J →ₗ[K] U ⧸ liftable t J :=
  (liftable t J).mkQ.comp ((LinearMap.fst K U V).comp (solutions t J).subtype)

/-- Projection to coker J. Its image consists exactly of classes killed by t. -/
def torsion : solutions t J →ₗ[K] V ⧸ LinearMap.range J :=
  (LinearMap.range J).mkQ.comp ((LinearMap.snd K U V).comp (solutions t J).subtype)

theorem torsion_iff (comm : ∀ x, J (t • x) = t • J x) (y : V) :
    (LinearMap.range J).mkQ y ∈ LinearMap.range (torsion t J) ↔
      t • y ∈ LinearMap.range J := by
  constructor
  · rintro ⟨⟨⟨x,z⟩,hp⟩,he⟩
    change (LinearMap.range J).mkQ z = (LinearMap.range J).mkQ y at he
    have hz : y - z ∈ LinearMap.range J := by
      have hzq : (LinearMap.range J).mkQ (y-z) = 0 := by
        rw [map_sub,he,sub_self]
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hzq
    obtain ⟨u,hu⟩ := LinearMap.mem_range.mp hz
    have h := (mem_solutions t J x z).mp hp
    exact ⟨x + t • u, by rw [map_add, h, comm, hu, smul_sub]; abel⟩
  · rintro ⟨x,hx⟩
    exact ⟨⟨(x,y),(mem_solutions t J x y).mpr hx⟩,rfl⟩

theorem same_kernel (comm : ∀ x, J (t • x) = t • J x) (flat : Function.Injective (parameter K t V)) :
    LinearMap.ker (central t J) = LinearMap.ker (torsion t J) := by
  apply SetLike.ext
  intro p
  rcases p with ⟨⟨x,y⟩,hp⟩
  have hxy := (mem_solutions t J x y).mp hp
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change (liftable t J).mkQ x = 0 ↔ (LinearMap.range J).mkQ y = 0
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.Quotient.mk_eq_zero]
  unfold liftable
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
    obtain ⟨u,hu⟩ := LinearMap.mem_range.mp hb
    change t • u = b at hu
    refine LinearMap.mem_range.mpr ⟨u,flat ?_⟩
    change t • J u = t • y
    rw [← hxy, ← hab, ← hu, map_add, LinearMap.mem_ker.mp ha, zero_add, comm]
  · rintro ⟨u,hu⟩
    refine Submodule.mem_sup.mpr ⟨x - t • u, LinearMap.mem_ker.mpr ?_, t • u,
      LinearMap.mem_range.mpr ⟨u,rfl⟩, sub_add_cancel _ _⟩
    rw [map_sub, hxy, comm, hu, sub_self]

def defectEquivTorsion (comm : ∀ x, J (t • x) = t • J x) (flat : Function.Injective (parameter K t V)) :
    LinearMap.range (central t J) ≃ₗ[K] LinearMap.range (torsion t J) :=
  (central t J).quotKerEquivRange.symm.trans
    ((Submodule.quotEquivOfEq _ _ (same_kernel t J comm flat)).trans
      (torsion t J).quotKerEquivRange)

/-- A distinguished base-direction class suffices. We only need a
power of t to kill that class, not a uniform bound on the whole cokernel. -/
theorem last_nonzero (w : V) (nw : w ∉ LinearMap.range J)
    (kill : ∃ n : ℕ, (t ^ n) • w ∈ LinearMap.range J) :
    ∃ y : V, y ∉ LinearMap.range J ∧ t • y ∈ LinearMap.range J := by
  obtain ⟨n,hn⟩ := kill
  induction n with
  | zero => exact (nw (by simpa using hn)).elim
  | succ n ih =>
    by_cases h : t ^ n • w ∈ LinearMap.range J
    · exact ih h
    · exact ⟨_,h,by rw [← mul_smul, ← pow_succ']; exact hn⟩

/-- The ambient presentation, special tangent frame, generic rank
bound, parameter regularity and isolated Jacobian cokernel. -/
structure ParameterData (A : Type*) [CommRing A] [Algebra K A] where
  commute : ∀ x, J (t • x) = t • J x
  regular : Function.Injective (parameter K t V)
  rank : SurfaceRank K t
  direction : V
  ambient : AmbientPresentation A t J direction
  generic : ∃ n : ℕ, (t ^ n) • direction ∈ LinearMap.range J
  isolated : FiniteDimensional K (V ⧸ LinearMap.range J)

theorem defect_positive [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    (P : ParameterData t J A) :
    0 < Module.finrank K (LinearMap.range (central t J)) := by
  have hn : P.direction ∉ LinearMap.range J := by
    rintro ⟨x,hx⟩
    obtain ⟨D,hd⟩ := P.ambient.descend x hx
    exact no_horizontal_derivation t (volumeIdeal K t) P.rank.proper P.rank.generic D hd
      (volumeIdeal_stable D hd)
  obtain ⟨y,hy,ht⟩ := last_nonzero t J P.direction hn P.generic
  obtain ⟨p,hp⟩ := (torsion_iff t J P.commute y).mpr ht
  have hne : torsion t J p ≠ 0 := by
    rw [hp, Submodule.mkQ_apply]
    intro h
    apply hy
    simpa only [Submodule.Quotient.mk_eq_zero] using h
  have hc : central t J p ≠ 0 := by
    intro he
    have hm : p ∈ LinearMap.ker (central t J) := LinearMap.mem_ker.mpr he
    rw [same_kernel t J P.commute P.regular] at hm
    exact hne (LinearMap.mem_ker.mp hm)
  letI : FiniteDimensional K (V ⧸ LinearMap.range J) := P.isolated
  letI : FiniteDimensional K (LinearMap.range (torsion t J)) := inferInstance
  letI : FiniteDimensional K (LinearMap.range (central t J)) :=
    Module.Finite.equiv (defectEquivTorsion t J P.commute P.regular).symm
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨central t J p,LinearMap.mem_range.mpr ⟨p,rfl⟩⟩,fun h => hc (congrArg Subtype.val h)⟩

end QHD.Deformation

#print axioms QHD.Deformation.no_horizontal_derivation
#print axioms QHD.Deformation.defectEquivTorsion
#print axioms QHD.Deformation.defect_positive
