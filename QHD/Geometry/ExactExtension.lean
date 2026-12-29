import QHD.Geometry.NormalKoszul

/-! Elementary exactness under extensions for three-term complexes.
This is the algebra needed to pass from the logarithmic complex on a
single component quotient to its extension over an exceptional cycle.
The eventual sheaf statement can use this at stalks, after constructing
the quotient maps geometrically. -/

namespace QHD.Geometry

variable {K : Type*} [Field K]

/-- Exactness including zero at both ends. -/
def ExactThree {X Y Z : Type*} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧
    ∀ y, g y = 0 ↔ ∃ x, f x = y

section

variable {A₀ A₁ A₂ B₀ B₁ B₂ C₀ C₁ C₂ : Type*}
variable [AddCommGroup A₀] [Module K A₀] [AddCommGroup A₁] [Module K A₁]
  [AddCommGroup A₂] [Module K A₂] [AddCommGroup B₀] [Module K B₀]
  [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₂] [Module K B₂]
  [AddCommGroup C₀] [Module K C₀] [AddCommGroup C₁] [Module K C₁]
  [AddCommGroup C₂] [Module K C₂]

/-- A degreewise short exact sequence of three-term complexes has exact
middle complex whenever both outside complexes are exact. Every
commuting square is an explicit hypothesis; the proof is a diagram chase. -/
theorem exact_of_extension
    (a₀ : A₀ →ₗ[K] A₁) (a₁ : A₁ →ₗ[K] A₂)
    (b₀ : B₀ →ₗ[K] B₁) (b₁ : B₁ →ₗ[K] B₂)
    (c₀ : C₀ →ₗ[K] C₁) (c₁ : C₁ →ₗ[K] C₂)
    (i₀ : A₀ →ₗ[K] B₀) (i₁ : A₁ →ₗ[K] B₁) (i₂ : A₂ →ₗ[K] B₂)
    (p₀ : B₀ →ₗ[K] C₀) (p₁ : B₁ →ₗ[K] C₁) (p₂ : B₂ →ₗ[K] C₂)
    (hA : ExactThree a₀ a₁) (hC : ExactThree c₀ c₁)
    (h₀ : ExactThree i₀ p₀) (h₁ : ExactThree i₁ p₁) (h₂ : ExactThree i₂ p₂)
    (sqᵢ₀ : ∀ x, b₀ (i₀ x) = i₁ (a₀ x))
    (sqᵢ₁ : ∀ x, b₁ (i₁ x) = i₂ (a₁ x))
    (sqₚ₀ : ∀ x, p₁ (b₀ x) = c₀ (p₀ x))
    (sqₚ₁ : ∀ x, p₂ (b₁ x) = c₁ (p₁ x))
    (complexB : ∀ x, b₁ (b₀ x) = 0) : ExactThree b₀ b₁ := by
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity in degree zero.
    have hk : ∀ x, b₀ x = 0 → x = 0 := by
      intro x hx
      have hp : c₀ (p₀ x) = 0 := by rw [← sqₚ₀, hx, map_zero]
      have hp' : p₀ x = 0 := hC.1 (by simpa using hp)
      obtain ⟨u,hu⟩ := (h₀.2.2 x).mp hp'
      have hi : i₁ (a₀ u) = 0 := by rw [← sqᵢ₀, hu, hx]
      have ha : a₀ u = 0 := h₁.1 (by simpa using hi)
      have hz : u = 0 := hA.1 (by simpa using ha)
      rw [← hu, hz, map_zero]
    intro x y hxy
    have h : b₀ (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hk (x-y) h)
  · -- Surjectivity in degree two.
    intro y
    obtain ⟨z,hz⟩ := hC.2.1 (p₂ y)
    obtain ⟨v,hv⟩ := h₁.2.1 z
    have hp : p₂ (y-b₁ v) = 0 := by
      rw [map_sub, sqₚ₁, hv, hz, sub_self]
    obtain ⟨u,hu⟩ := (h₂.2.2 _).mp hp
    obtain ⟨w,hw⟩ := hA.2.1 u
    refine ⟨v+i₁ w,?_⟩
    rw [map_add, sqᵢ₁, hw, hu]
    abel
  · intro y
    constructor
    · intro hy
      have hp : c₁ (p₁ y) = 0 := by rw [← sqₚ₁, hy, map_zero]
      obtain ⟨z,hz⟩ := (hC.2.2 _).mp hp
      obtain ⟨v,hv⟩ := h₀.2.1 z
      have hp' : p₁ (y-b₀ v) = 0 := by
        rw [map_sub, sqₚ₀, hv, hz, sub_self]
      obtain ⟨u,hu⟩ := (h₁.2.2 _).mp hp'
      have hi : i₂ (a₁ u) = 0 := by
        rw [← sqᵢ₁, hu, map_sub, hy, complexB, sub_self]
      have ha : a₁ u = 0 := h₂.1 (by simpa using hi)
      obtain ⟨w,hw⟩ := (hA.2.2 _).mp ha
      refine ⟨v+i₀ w,?_⟩
      rw [map_add, sqᵢ₀, hw, hu]
      abel
    · rintro ⟨v,hv⟩
      rw [← hv, complexB]

end

/-- Linear-map versions of the normal logarithmic differential. -/
def normalD0Linear {V : Type*} [AddCommGroup V] [Module K V]
    (r : K) (T : V →ₗ[K] V) : V →ₗ[K] V × V where
  toFun := normalD0 r T
  map_add' x y := by
    apply Prod.ext <;> simp [normalD0,smul_add]
  map_smul' a x := by
    apply Prod.ext <;> simp [normalD0,smul_smul,mul_comm]

def normalD1Linear {V : Type*} [AddCommGroup V] [Module K V]
    (r : K) (T : V →ₗ[K] V) : V × V →ₗ[K] V where
  toFun := normalD1 r T
  map_add' x y := by
    simp [normalD1,smul_add] <;> abel
  map_smul' a x := by
    simp [normalD1,smul_sub,smul_smul,mul_comm]

/-- The component quotient gives exactly the input for the extension
lemma, rather than just a numerical dimension assertion. -/
theorem normal_exact_three {V : Type*} [AddCommGroup V] [Module K V]
    (r : K) (hr : r ≠ 0) (T : V →ₗ[K] V) :
    ExactThree (normalD0Linear r T) (normalD1Linear r T) := by
  refine ⟨normalD0_injective r hr T, normalD1_surjective r hr T, ?_⟩
  intro y
  exact normal_exact_middle r hr T y

end QHD.Geometry

#print axioms QHD.Geometry.exact_of_extension
#print axioms QHD.Geometry.normal_exact_three
