import QHD.Geometry.CoreFields
import QHD.Geometry.ExactDimensions
import QHD.Geometry.LogComparison
import QHD.Algebra.TangentialVanishing

/-! Linear consequences of the normal and tangential coordinates. -/

noncomputable section

namespace QHD.Geometry
open QHD.Numerical QHD.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
variable {U V W Y : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]

/-- On a permitted component the tangent quotient has no sections.
The normal inclusion is therefore onto. Commutativity and the scalar
residue formula then compare the two restriction images. -/
theorem residue_image_bound (r : U →ₗ[K] V) (s : W →ₗ[K] Y)
    [FiniteDimensional K V] [FiniteDimensional K Y]
    (normal : Y →ₗ[K] V) (hn : Function.Surjective normal)
    (u : U →ₗ[K] W) (v : V →ₗ[K] Y) (c : K) (hc : c ≠ 0)
    (comm : ∀ x, v (r x) = s (u x)) (act : ∀ y, v (normal y) = c • y) :
    Module.finrank K (LinearMap.range r) ≤ Module.finrank K (LinearMap.range s) := by
  have hv : Function.Injective v := by
    intro x y he
    obtain ⟨a,rfl⟩ := hn x
    obtain ⟨b,rfl⟩ := hn y
    rw [act,act] at he
    have hab : a = b := by
      have hh := congrArg (fun z : Y => c⁻¹ • z) he
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh
    rw [hab]
  let j : LinearMap.range r →ₗ[K] LinearMap.range s :=
    (v.comp (LinearMap.range r).subtype).codRestrict (LinearMap.range s) (by
      intro x
      obtain ⟨a,ha⟩ := LinearMap.mem_range.mp x.property
      exact LinearMap.mem_range.mpr ⟨u a, by
        change s (u a) = v x.val
        rw [← comm, ha]⟩)
  apply image_le_of_injective j
  intro x y he
  exact Subtype.ext (hv (congrArg Subtype.val he))

/-- The components with zero tangential degree, inside the actual block. -/
def interiorVertices (M : Intersection ι) (z : RCycle ι) : Finset ι :=
  Finset.univ.filter (fun i => 0 < zeroBlock M z i ∧
    M.irow (beforeZeros M z) i = logDegree M i)

/-- Tangential coordinates in the zero-residue block. No comparison
of ranks and no conormal inclusion are part of this description. -/
structure ZeroCoordinates (M : Intersection ι) (z : RCycle ι)
    (K : Type*) [Field K] (U : Type*) [AddCommGroup U] [Module K U] where
  tangent : U →ₗ[K] (ι → K)
  outside : ∀ x i, i ∉ interiorVertices M z → tangent x i = 0
  points : ι → ι → K
  transition : ι → ι → K
  distinct : ∀ i ∈ interiorVertices M z, Set.InjOn (points i) (↑(M.neighbors i) : Set ι)
  reciprocal : ∀ i ∈ interiorVertices M z, ∀ j ∈ interiorVertices M z,
    M.Adjacent i j → transition i j * transition j i = 1
  polynomial : U → ι → Polynomial K
  degree : ∀ x i, i ∈ interiorVertices M z →
    (polynomial x i).degree < ((M.neighbors i).card : WithBot ℕ)
  leading : ∀ x i, i ∈ interiorVertices M z →
    (polynomial x i).coeff ((M.neighbors i).card - 1) = (M.entry i i : K) * tangent x i
  matching : ∀ x i, i ∈ interiorVertices M z → ∀ j, M.Adjacent i j →
    (polynomial x i).eval (points i j) =
      if j ∈ interiorVertices M z then
        transition i j * ((nodePolynomial (M.neighbors j) (points j)).derivative.eval
          (points j i)) * tangent x j
      else 0

section
variable {M : Intersection ι} {z : RCycle ι}

theorem ZeroCoordinates.vanish_of_det_ne_zero (Z : ZeroCoordinates M z K U)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (forest : LeafPeelable M.Adjacent)
    (hdet : ((M.principal (interiorVertices M z)).integralMatrix.det : K) ≠ 0) :
    ∀ x i, Z.tangent x i = 0 := by
  intro x i
  by_cases hi : i ∈ interiorVertices M z
  · obtain ⟨lam,hdiag,hrecip,hrow⟩ := M.tangential_matching_rows (interiorVertices M z)
      simple Z.points Z.transition (Z.polynomial x) (Z.tangent x) Z.distinct
      (Z.degree x) (Z.leading x) Z.reciprocal (Z.matching x)
    exact M.principal_twisted_kernel_of_det_ne_zero _ hdet lam (Z.tangent x)
      hdiag hrecip forest hrow i hi
  · exact Z.outside x i hi

theorem ZeroCoordinates.vanish_of_principalBadInteger (Z : ZeroCoordinates M z K U)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (forest : LeafPeelable M.Adjacent) (hbad : (M.principalBadInteger : K) ≠ 0) :
    ∀ x i, Z.tangent x i = 0 :=
  Z.vanish_of_det_ne_zero simple forest (M.principal_det_ne_zero_of_badInteger hbad _)

end

theorem ZeroCoordinates.vanish [Algebra ℚ K] {M : Intersection ι} {z : RCycle ι}
    (Z : ZeroCoordinates M z K U)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (forest : LeafPeelable M.Adjacent) : ∀ x i, Z.tangent x i = 0 := by
  letI : CharZero K := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ K).injective
    simpa using h⟩
  have hdet : ((M.principal (interiorVertices M z)).integralMatrix.det : K) ≠ 0 := by
    exact_mod_cast (M.principal (interiorVertices M z)).integralMatrix_det_ne_zero
  exact Z.vanish_of_det_ne_zero simple forest hdet

/-- An injective restriction of U lying in the image of V suffices.
No linear choice of preimages and no finiteness of W are required. -/
theorem dim_le_of_matching [FiniteDimensional K U] [FiniteDimensional K V]
    (a : U →ₗ[K] W) (b : V →ₗ[K] W) (ha : Function.Injective a)
    (matchAt : ∀ x, ∃ y, b y = a x) : Module.finrank K U ≤ Module.finrank K V := by
  have he : LinearMap.range a ≤ LinearMap.range b := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_range.mpr (matchAt x)
  have h := Submodule.finrank_mono he
  rw [range_dim_of_injective a ha] at h
  have r := LinearMap.finrank_range_add_finrank_ker b
  omega

end QHD.Geometry

#print axioms QHD.Geometry.residue_image_bound
#print axioms QHD.Geometry.ZeroCoordinates.vanish
#print axioms QHD.Geometry.dim_le_of_matching
