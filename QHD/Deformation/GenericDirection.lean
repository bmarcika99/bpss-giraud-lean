import Mathlib

/-!
# Clearing the denominators of a generic parameter derivation

B may be a localization of a finitely generated K-algebra. In particular
one cannot simply choose a finite set of algebra generators of B. A single
exponent for the generators of the smaller algebra works for all fractions
whose denominators are units in B.
-/

noncomputable section

namespace QHD.Deformation

variable {K B C : Type*} [Field K] [CommRing B] [CommRing C]
  [Algebra K B] [Algebra K C]

/-- An embedding into the parameter localization and an extension of
d/dt there. The fraction condition describes essential finite type. -/
structure GenericDirection (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t : B) (C : Type*) [CommRing C] [Algebra K C] where
  j : B →ₐ[K] C
  faithful : Function.Injective j
  denominators : ∀ x : C, ∃ (n : ℕ) (b : B), j b = j t ^ n * x
  D : Derivation K C C
  dt : D (j t) = 1
  generators : Finset B
  fractions : ∀ x : B, ∃ b c : B, b * c = 1 ∧
    b ∈ Algebra.adjoin K (generators : Set B) ∧ x * b ∈ Algebra.adjoin K (generators : Set B)

namespace GenericDirection

variable {t : B} (G : GenericDirection K t C)

def clearsAt (n : ℕ) (x : B) : Prop :=
  ∃ y : B, G.j y = G.j t ^ n * G.D (G.j x)

theorem higher {n : ℕ} {x : B} (h : G.clearsAt n x) (m : ℕ) : G.clearsAt (n+m) x := by
  obtain ⟨y,hy⟩ := h
  exact ⟨t ^ m * y, by rw [map_mul,map_pow,hy,pow_add]; ring⟩

theorem uniform (s : Finset B) : ∃ n, ∀ x ∈ s, G.clearsAt n x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,y,hy⟩ := G.denominators (G.D (G.j a))
    refine ⟨n+m,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · rw [Nat.add_comm]
      exact G.higher (n := m) ⟨y,hy⟩ n
    · exact G.higher (hn x h) m

def cleared (n : ℕ) : Subalgebra K B where
  carrier := {x | G.clearsAt n x}
  algebraMap_mem' := by
    intro k
    exact ⟨0,by rw [G.j.commutes,Derivation.map_algebraMap,mul_zero,map_zero]⟩
  zero_mem' := ⟨0,by simp⟩
  one_mem' := by
    have h : G.D 1 = 0 := G.D.map_one_eq_zero
    exact ⟨0,by rw [map_one,h,mul_zero,map_zero]⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by rw [map_add, hx, hy, map_add, map_add, mul_add]⟩
  mul_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨a*y + b*x,?_⟩
    rw [map_add,map_mul,map_mul,hy,hx,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    ring

theorem uniform_on_ring : ∃ n, ∀ x, G.clearsAt n x := by
  obtain ⟨n,hn⟩ := G.uniform G.generators
  have hsub : Algebra.adjoin K (G.generators : Set B) ≤ G.cleared n :=
    Algebra.adjoin_le (fun x hx => hn x hx)
  refine ⟨n,?_⟩
  intro x
  obtain ⟨b,c,hc,hb,hx⟩ := G.fractions x
  obtain ⟨u,hu⟩ := (show G.clearsAt n b from hsub hb)
  obtain ⟨v,hv⟩ := (show G.clearsAt n (x*b) from hsub hx)
  rw [map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hv
  have hbc : G.j b * G.j c = 1 := by rw [← map_mul,hc,map_one]
  refine ⟨(v - x*u)*c,?_⟩
  rw [map_mul,map_sub,map_mul,hv,hu]
  calc
    _ = (G.j t ^ n * G.D (G.j x)) * (G.j b * G.j c) := by ring
    _ = _ := by rw [hbc,mul_one]

include G in
theorem power : ∃ (n : ℕ) (d : Derivation K B B), d t = t ^ n := by
  obtain ⟨n,hn⟩ := G.uniform_on_ring
  unfold clearsAt at hn
  choose e he using hn
  let v : B →ₗ[K] B :=
    { toFun := e
      map_add' := by
        intro a b
        apply G.faithful
        simp only [he,map_add,mul_add]
      map_smul' := by
        intro k a
        apply G.faithful
        change G.j (e (k • a)) = G.j (k • e a)
        simp only [he,map_smul,Derivation.map_smul,mul_smul_comm] }
  have hv : ∀ a b, v (a*b) = a • v b + b • v a := by
    intro a b
    apply G.faithful
    change G.j (e (a*b)) = G.j (a • e b + b • e a)
    simp only [smul_eq_mul, map_add, map_mul, he, Derivation.leibniz]
    ring
  refine ⟨n,Derivation.mk' v hv,G.faithful ?_⟩
  change G.j (e t) = G.j (t ^ n)
  rw [he,G.dt,mul_one,map_pow]

end GenericDirection
end QHD.Deformation

#print axioms QHD.Deformation.GenericDirection.uniform
#print axioms QHD.Deformation.GenericDirection.uniform_on_ring
#print axioms QHD.Deformation.GenericDirection.power
