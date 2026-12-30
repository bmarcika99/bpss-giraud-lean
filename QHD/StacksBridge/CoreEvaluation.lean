import QHD.Log.ChainCharts
import QHD.StacksBridge.DivisorialModel

/-!
# Derive core matching and detection from component sections

The component bound follows from the actual normal sequence and the
two projective-line restrictions. For valency two the affine gluing
calculation fills the bound. At higher valency a single normal section
fills it. Detection on the reduced union remains a geometric input.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {A K : Type u} [CommRing A] [Field K]
  {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}

abbrev CoreSpace (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (S : X.Modules) (i : ι) :=
  fieldH ρ f 0 (onComponent E S 0 i)

structure CoreEvaluation (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (M : Intersection ι) (t : ComponentSequences E O S L) where
  ev : ∀ i : ι, ι → CoreSpace ρ f E S i →ₗ[K] K × K
  unitNormal : ∀ i, 3 ≤ M.valency i → ∃ y : CoreSpace ρ f E O i, ∀ j,
    M.Adjacent i j → ev i j (fieldMap ρ f 0 (t 0 i le_rfl).normal y) = (1,0)
  glue : ∀ i j k, M.valency i = 2 → M.Adjacent i j → M.Adjacent i k → j ≠ k →
    QHD.Log.ChainGlue (-M.entry i i).toNat (ev i j) (ev i k)
  crossing : ∀ x i j, CoreEdge M i j →
    (ev i j (restriction ρ f E S 0 (basisCycle i) x)).2 =
    (ev j i (restriction ρ f E S 0 (basisCycle j) x)).1
  detect : ∀ x, (∀ i, 0 < M.innerCycle i →
    restriction ρ f E S 0 (basisCycle i) x = 0) →
    restriction ρ f E S 0 M.innerCycle x = 0

/-- Core data with the algebraic endpoint calculation, valid over finite fields. -/
structure CoreEndpointEvaluation (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (M : Intersection ι) (t : ComponentSequences E O S L) where
  ev : ∀ i : ι, ι → CoreSpace ρ f E S i →ₗ[K] K × K
  unitNormal : ∀ i, 3 ≤ M.valency i → ∃ y : CoreSpace ρ f E O i, ∀ j,
    M.Adjacent i j → ev i j (fieldMap ρ f 0 (t 0 i le_rfl).normal y) = (1,0)
  endpoints : ∀ i j k, M.valency i = 2 → M.Adjacent i j → M.Adjacent i k → j ≠ k →
    Function.Injective (ev i j) ∧ ∀ x,
      ev i k x = ((ev i j x).1 + ((-M.entry i i).toNat : K) * (ev i j x).2,
        -(ev i j x).2)
  crossing : ∀ x i j, CoreEdge M i j →
    (ev i j (restriction ρ f E S 0 (basisCycle i) x)).2 =
    (ev j i (restriction ρ f E S 0 (basisCycle j) x)).1
  detect : ∀ x, (∀ i, 0 < M.innerCycle i →
    restriction ρ f E S 0 (basisCycle i) x = 0) →
    restriction ρ f E S 0 M.innerCycle x = 0

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι}
    {t : ComponentSequences E O S L}

theorem core_dimension (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) (i : ι) :
    FiniteDimensional K (CoreSpace ρ f E S i) ∧
    (Module.finrank K (CoreSpace ρ f E S i) : ℤ) ≤ 1 + max 0 (3 - M.valency i) := by
  letI fo := (components_finite_of_p1 ρ f E o 0 i le_rfl).1
  letI fl := (components_finite_of_p1 ρ f E l 0 i le_rfl).1
  let n := t 0 i le_rfl
  have he : ExactAt (fieldMap ρ f 0 n.normal) (fieldMap ρ f 0 n.tangent) :=
    field_exact ρ f (ShortComplex.mk n.normal n.tangent n.zero) n.exactness 0
  letI fs := finite_middle he
  have hd := exact_dim_le he
  have a := (dimensions_of_p1 ρ f E o (B := 0) le_rfl i).1
  have b := (dimensions_of_p1 ρ f E l (B := 0) le_rfl i).1
  simp [logDegree,irow,hDim] at a b
  refine ⟨fs,?_⟩
  unfold CoreSpace
  omega

private theorem core_neighbor (hc : M.CutConnected) (nodes : TwoNodes M)
    {i : ι} (hi : 0 < M.innerCycle i) : ∃ j, CoreEdge M i j := by
  obtain ⟨a,b,hab,ha,hb⟩ := nodes
  have hp : ∃ j ∉ ({i} : Finset ι), 0 < M.innerCycle j := by
    by_cases h : a = i
    · subst a
      exact ⟨b,by simp [Ne.symm hab],by simp [innerCycle,show 2 ≤ M.valency b by omega]⟩
    · exact ⟨a,by simp [h],by simp [innerCycle,show 2 ≤ M.valency a by omega]⟩
  obtain ⟨u,hu,v,_,_,hv,e⟩ := M.connectedSupport_of_inner hc le_rfl {i}
    ⟨i,Finset.mem_singleton_self _,hi⟩ hp
  have he := Finset.mem_singleton.mp hu
  subst u
  exact ⟨v,hi,hv,e⟩

private theorem other_neighbor (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    {i j : ι} (hj : M.Adjacent i j) (hi : M.valency i = 2) :
    ∃ k, M.Adjacent i k ∧ j ≠ k := by
  by_contra hn
  have h : M.valency i = M.offWeight i j := by
    unfold valency
    apply Finset.sum_eq_single j
    · intro k _ hkj
      by_cases e : i = k
      · simp [offWeight,e]
      · have hk : ¬ 0 < M.entry i k := fun he => hn ⟨k,⟨e,he⟩,Ne.symm hkj⟩
        have h0 := M.offdiag i k e
        simp only [offWeight,if_neg e]
        omega
    · simp
  rw [simple i j hj] at h
  omega

namespace CoreEvaluation

variable (C : CoreEvaluation ρ f M t)

theorem at_node {i j : ι} (hi : 3 ≤ M.valency i) (hj : M.Adjacent i j)
    [FiniteDimensional K (CoreSpace ρ f E S i)]
    (hd : Module.finrank K (CoreSpace ρ f E S i) ≤ 1) (x : CoreSpace ρ f E S i) :
    ((C.ev i j x).1 = 0 → x = 0) ∧
    ∀ k, M.Adjacent i k → C.ev i k x = ((C.ev i j x).1,0) := by
  obtain ⟨y,hy⟩ := C.unitNormal i hi
  obtain ⟨hx,h⟩ := QHD.Log.generated_by_normal (M.Adjacent i) (C.ev i) hd _ hy hj x
  exact ⟨fun hz => by rw [hz,zero_smul] at hx; exact hx,h⟩

include C in
theorem coordinates (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (hc : M.CutConnected) (nodes : TwoNodes M)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (hd : ∀ i, M.entry i i ≤ -2) :
    CoreCoordinates ρ f E M S := by
  intro x
  let u : ∀ i, CoreSpace ρ f E S i := fun i =>
    restriction ρ f E S 0 (basisCycle i) x
  let a := fun i j => (C.ev i j (u i)).1
  have cross (i j : ι) (e : CoreEdge M i j) : (C.ev i j (u i)).2 = a j i :=
    C.crossing x i j e
  have node (i j : ι) (e : CoreEdge M i j) (hi : 3 ≤ M.valency i) :
      (a i j = 0 → u i = 0) ∧ ∀ k, M.Adjacent i k → C.ev i k (u i) = (a i j,0) := by
    obtain ⟨fin,h⟩ := core_dimension o l t i
    letI := fin
    exact C.at_node hi e.2.2 (by omega) (u i)
  have chain (i j k : ι) (hi : M.valency i = 2) (hj : M.Adjacent i j)
      (hk : M.Adjacent i k) (ne : j ≠ k) :
      Function.Injective (C.ev i j) ∧ C.ev i k (u i) =
        (a i j + ((-M.entry i i : ℤ) : K) * (C.ev i j (u i)).2,-(C.ev i j (u i)).2) := by
    obtain ⟨fin,h⟩ := core_dimension o l t i
    letI := fin
    obtain ⟨hin,he⟩ := (C.glue i j k hi hj hk ne).identify (by omega)
    have h₀ : 0 ≤ -M.entry i i := by have := hd i; omega
    have hcst : (((-M.entry i i).toNat : ℕ) : K) = ((-M.entry i i : ℤ) : K) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg h₀]
    have eq := he (u i)
    rw [hcst] at eq
    exact ⟨hin,eq⟩
  refine ⟨a,⟨?_,?_,?_⟩,?_⟩
  · intro i j e hi
    exact (cross i j e).symm.trans (congrArg Prod.snd ((node i j e hi).2 j e.2.2))
  · intro i j k e g hi
    exact (congrArg Prod.fst ((node i j e hi).2 k g.2.2)).symm
  · intro i j k e g ne hi
    have eq := (chain i j k hi e.2.2 g.2.2 ne).2
    rw [cross i j e] at eq
    exact ⟨congrArg Prod.fst eq,(cross i k g).symm.trans (congrArg Prod.snd eq)⟩
  · intro h
    apply C.detect
    intro i hi
    obtain ⟨j,e⟩ := core_neighbor hc nodes hi
    by_cases h₃ : 3 ≤ M.valency i
    · exact (node i j e h₃).1 (h i j e)
    have h₂ : M.valency i = 2 := by
      by_cases h₂ : 2 ≤ M.valency i
      · omega
      · simp [innerCycle,h₂] at hi
    obtain ⟨k,hk,ne⟩ := other_neighbor simple e.2.2 h₂
    change u i = 0
    apply (chain i j k h₂ e.2.2 hk ne).1
    rw [map_zero]
    exact Prod.ext (h i j e) ((cross i j e).trans (h j i e.symm))

end CoreEvaluation

namespace CoreEndpointEvaluation

variable (C : CoreEndpointEvaluation ρ f M t)

theorem at_node {i j : ι} (hi : 3 ≤ M.valency i) (hj : M.Adjacent i j)
    [FiniteDimensional K (CoreSpace ρ f E S i)]
    (hd : Module.finrank K (CoreSpace ρ f E S i) ≤ 1) (x : CoreSpace ρ f E S i) :
    ((C.ev i j x).1 = 0 → x = 0) ∧
    ∀ k, M.Adjacent i k → C.ev i k x = ((C.ev i j x).1,0) := by
  obtain ⟨y,hy⟩ := C.unitNormal i hi
  obtain ⟨hx,h⟩ := QHD.Log.generated_by_normal (M.Adjacent i) (C.ev i) hd _ hy hj x
  exact ⟨fun hz => by rw [hz,zero_smul] at hx; exact hx,h⟩

include C in
theorem coordinates (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (hc : M.CutConnected) (nodes : TwoNodes M)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (hd : ∀ i, M.entry i i ≤ -2) :
    CoreCoordinates ρ f E M S := by
  intro x
  let u : ∀ i, CoreSpace ρ f E S i := fun i =>
    restriction ρ f E S 0 (basisCycle i) x
  let a := fun i j => (C.ev i j (u i)).1
  have cross (i j : ι) (e : CoreEdge M i j) : (C.ev i j (u i)).2 = a j i :=
    C.crossing x i j e
  have node (i j : ι) (e : CoreEdge M i j) (hi : 3 ≤ M.valency i) :
      (a i j = 0 → u i = 0) ∧ ∀ k, M.Adjacent i k → C.ev i k (u i) = (a i j,0) := by
    obtain ⟨fin,h⟩ := core_dimension o l t i
    letI := fin
    exact C.at_node hi e.2.2 (by omega) (u i)
  have chain (i j k : ι) (hi : M.valency i = 2) (hj : M.Adjacent i j)
      (hk : M.Adjacent i k) (ne : j ≠ k) :
      Function.Injective (C.ev i j) ∧ C.ev i k (u i) =
        (a i j + ((-M.entry i i : ℤ) : K) * (C.ev i j (u i)).2,-(C.ev i j (u i)).2) := by
    obtain ⟨fin,h⟩ := core_dimension o l t i
    letI := fin
    obtain ⟨hin,he⟩ := C.endpoints i j k hi hj hk ne
    have h₀ : 0 ≤ -M.entry i i := by have := hd i; omega
    have hcst : (((-M.entry i i).toNat : ℕ) : K) = ((-M.entry i i : ℤ) : K) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg h₀]
    have eq := he (u i)
    rw [hcst] at eq
    exact ⟨hin,eq⟩
  refine ⟨a,⟨?_,?_,?_⟩,?_⟩
  · intro i j e hi
    exact (cross i j e).symm.trans (congrArg Prod.snd ((node i j e hi).2 j e.2.2))
  · intro i j k e g hi
    exact (congrArg Prod.fst ((node i j e hi).2 k g.2.2)).symm
  · intro i j k e g ne hi
    have eq := (chain i j k hi e.2.2 g.2.2 ne).2
    rw [cross i j e] at eq
    exact ⟨congrArg Prod.fst eq,(cross i k g).symm.trans (congrArg Prod.snd eq)⟩
  · intro h
    apply C.detect
    intro i hi
    obtain ⟨j,e⟩ := core_neighbor hc nodes hi
    by_cases h₃ : 3 ≤ M.valency i
    · exact (node i j e h₃).1 (h i j e)
    have h₂ : M.valency i = 2 := by
      by_cases h₂ : 2 ≤ M.valency i
      · omega
      · simp [innerCycle,h₂] at hi
    obtain ⟨k,hk,ne⟩ := other_neighbor simple e.2.2 h₂
    change u i = 0
    apply (chain i j k h₂ e.2.2 hk ne).1
    rw [map_zero]
    exact Prod.ext (h i j e) ((cross i j e).trans (h j i e.symm))

end CoreEndpointEvaluation
end QHD.StacksBridge

#print axioms QHD.StacksBridge.core_dimension
#print axioms QHD.StacksBridge.CoreEvaluation.at_node
#print axioms QHD.StacksBridge.CoreEvaluation.coordinates
