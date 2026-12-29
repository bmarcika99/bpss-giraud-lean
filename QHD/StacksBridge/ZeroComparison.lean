import QHD.StacksBridge.MarkedBranches
import QHD.StacksBridge.LogResolution

/-!
# From normalization and local coordinates to the zero-block comparison

No degree, leading coefficient, vanishing of the tangential projection
or polynomial matching equation is assumed. The argument includes
boundary components and allows the entire zero block to be empty.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Algebra QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι} {z : RCycle ι}
    {t : ComponentSequences E O S L}

namespace MarkedBranches

variable (D : MarkedBranches ρ f M z t) (hz : M.IsAnticanonical z)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)

include hz simple

theorem weight_le (i : ZeroVertex M z) :
    tangentWeight M z i.val ≤ ((M.neighbors i.val).card : ℤ) := by
  have h := zero_degree_le hz i.property
  unfold logDegree at h
  rw [count_marks simple] at h
  unfold tangentWeight
  omega

theorem boundary (x : zeroSections ρ f E M z S) (i : ι) (hi : i ∉ interiorVertices M z) :
    D.tau x i = 0 := by
  rw [D.tau_apply]
  by_cases h : 0 < zeroBlock M z i
  · let v : ZeroVertex M z := ⟨i,h⟩
    have hn : M.irow (beforeZeros M z) i ≠ logDegree M i :=
      fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he⟩)
    have hle := zero_degree_le hz h
    unfold logDegree at hle hn
    rw [count_marks simple] at hle hn
    change (D.along v.val x).coeff (M.neighbors v.val).card = 0
    rw [D.along_apply v]
    apply (D.tangentRegular v (D.fields.restrict v x)).coeff_zero
    change 2 - M.irow (beforeZeros M z) i < ((M.neighbors i).card : ℤ)
    omega
  · simp [along,h]

theorem shape (x : zeroSections ρ f E M z S) (i : ZeroVertex M z) :
    D.along i.val x = Polynomial.C (D.tau x i.val) *
      nodePolynomial (M.neighbors i.val) (D.mark i.val) := by
  rw [D.tau_apply,D.along_apply i]
  exact tangent_shape (D.distinct i) (D.tangentRegular i (D.fields.restrict i x)) (weight_le hz simple i)
    (fun j hj => D.logarithmic i (tangentProjection ρ f t i (D.fields.restrict i x)) j ((M.mem_neighbors i.val j).mp hj))

theorem tangent_zero (x : zeroSections ρ f E M z S) (i : ZeroVertex M z)
    (h : D.tau x i.val = 0) : D.along i.val x = 0 := by
  rw [D.shape hz simple x i,h,map_zero,zero_mul]

theorem project (x : zeroSections ρ f E M z S) (i : ZeroVertex M z)
    (h : D.tau x i.val = 0) : tangentProjection ρ f t i (D.fields.restrict i x) = 0 := by
  have he := D.tangent_zero hz simple x i h
  rw [D.along_apply i] at he
  exact D.faithful i (he.trans (map_zero _).symm)

theorem normal_coefficients (hc : M.CutConnected) (nodes : TwoNodes M)
    (x : zeroSections ρ f E M z S) (i : ZeroVertex M z) :
    (D.across i.val x).degree < ((M.neighbors i.val).card : WithBot ℕ) ∧
    (D.across i.val x).coeff ((M.neighbors i.val).card - 1) =
      (M.entry i.val i.val : K) * D.tau x i.val := by
  rw [D.tau_apply,D.along_apply i,D.across_apply i]
  exact normal_shape (marks_pos hc nodes i.val) (weight_le hz simple i)
    (D.tangentRegular i (D.fields.restrict i x)) (D.normalRegular i (D.fields.restrict i x))

theorem matching (x : zeroSections ρ f E M z S) {i : ι} (hi : i ∈ interiorVertices M z)
    (j : ι) (e : M.Adjacent i j) :
    (D.across i x).eval (D.mark i j) =
      if j ∈ interiorVertices M z then D.frameRatio i j *
        ((nodePolynomial (M.neighbors j) (D.mark j)).derivative.eval (D.mark j i)) * D.tau x j
      else 0 := by
  let v : ZeroVertex M z := ⟨i,(Finset.mem_filter.mp hi).2.1⟩
  let w : ZeroVertex M z := ⟨j,all_neighbors_in_zero hz hi e⟩
  have hm := D.agree x v w e
  have hs := D.shape hz simple x w
  rw [D.tau_apply] at hs
  have hd := tangent_derivative hs (D.mark j i)
  rw [← D.tau_apply] at hd
  change (D.along j x).derivative.eval (D.mark j i) =
    (nodePolynomial (M.neighbors j) (D.mark j)).derivative.eval (D.mark j i) * D.tau x j at hd
  change (D.across i x).eval (D.mark i j) =
    D.frameRatio i j * (D.along j x).derivative.eval (D.mark j i) at hm
  rw [hm,hd,← mul_assoc]
  by_cases hj : j ∈ interiorVertices M z
  · rw [if_pos hj]
  · rw [if_neg hj,D.boundary hz simple x j hj,mul_zero]

end MarkedBranches

namespace MarkedBranches

variable (D : MarkedBranches ρ f M z t)

def coordinates (hz : M.IsAnticanonical z)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (hc : M.CutConnected) (nodes : TwoNodes M) :
    ZeroCoordinates M z K (zeroSections ρ f E M z S) where
  tangent := D.tau
  outside := D.boundary hz simple
  points := D.mark
  transition := D.frameRatio
  distinct i hi := D.distinct ⟨i,(Finset.mem_filter.mp hi).2.1⟩
  reciprocal i _ j _ _ := D.reciprocal i j
  polynomial x i := D.across i x
  degree x i hi :=
    (D.normal_coefficients hz simple hc nodes x ⟨i,(Finset.mem_filter.mp hi).2.1⟩).1
  leading x i hi :=
    (D.normal_coefficients hz simple hc nodes x ⟨i,(Finset.mem_filter.mp hi).2.1⟩).2
  matching x _ hi j e := D.matching hz simple x hi j e

def normalization (hz : M.IsAnticanonical z)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (hc : M.CutConnected) (nodes : TwoNodes M) :
    ZeroNormalization ρ f t M z (D.coordinates hz simple hc nodes) where
  restrictS := D.fields.restrict
  restrictO := D.line.restrict
  detect := D.fields.detect
  project := D.project hz simple
  value := D.line.value
  crossing x i j e y hy h := D.crossing x i j e y hy (D.tangent_zero hz simple x j h)
  glue y hy := D.line.glue y (by
    intro i j e
    rw [hy i j e,hy j i (M.adjacent_symm e)] <;> rfl)

theorem zero_charts [Algebra ℚ K] (hz : M.IsAnticanonical z)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (hc : M.CutConnected) (nodes : TwoNodes M) (D : MarkedBranches ρ f M z t) :
    ZeroCharts ρ f E M O S L t := by
  intro z' hz'
  have he := M.anticanonical_unique hz' hz
  subst z'
  exact ⟨D.coordinates hz simple hc nodes,⟨D.normalization hz simple hc nodes⟩⟩

end MarkedBranches
end QHD.StacksBridge

#print axioms QHD.StacksBridge.MarkedBranches.shape
#print axioms QHD.StacksBridge.MarkedBranches.normal_coefficients
#print axioms QHD.StacksBridge.MarkedBranches.matching
#print axioms QHD.StacksBridge.MarkedBranches.normalization
#print axioms QHD.StacksBridge.MarkedBranches.zero_charts
