import QHD.StacksBridge.AxisOverlap
import QHD.StacksBridge.AxisScalars
import QHD.StacksBridge.ComponentPropagation

/-! # The exponent of a change of equation

Read the space of global sections in the two scalar charts, then
compare its dimension with the one from the embedded projective line.
The twist by Eᵢ determines the diagonal. The twist by Eᵢ + Eₖ still
has nonnegative degree, so it detects the other entries as well.
-/


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}


namespace AxisPatch

variable [Algebra K Γ(X,U.val)] {B : FramedOpen ρ f E O S L atlas U}
    (D : AxisPatch B)

theorem weight_step (hW : 0 ≤ W) (k : ι) :
    D.weight (bump W k) = B.ringData.j (D.x k) * D.weight W := by
  rw [weight,AffineRingData.product_step D.x W k hW,map_mul]
  <;> rfl

theorem single (k : ι) : D.weight (basisCycle k) = B.ringData.j (D.x k) := by
  have he := D.weight_step (W := 0) le_rfl k
  rw [bump_eq_add_basis,zero_add,show D.weight 0 = 1 by simp [weight,equationProduct],mul_one] at he
  exact he

end AxisPatch

namespace RationalPair.AxisTransition
open LaurentPolynomial

variable [O.IsCoherent] {F : RationalPair ρ f E O S L atlas}
    [Algebra K Γ(X,F.opens.U)] [Algebra K Γ(X,F.opens.V)]
    {D : AxisPatch F.left} {D' : AxisPatch F.right}
    (b : AxisTransition F D D') {s : H} {c : K} {n : ℤ}

include b

theorem compatible {x : fieldSections ρ f (onComponent E O W i) F.opens.U}
    {y : fieldSections ρ f (onComponent E O W i) F.opens.V}
    {p q : Polynomial K} (hx : D.Code W i x p) (hy : D'.Code W i y q)
    (hW : 0 ≤ W) (e : D'.weight W = s * D.weight W)
    (hr : (b.quotient i).Represents s (C c * T n)) :
    restrict ρ f _ F.opens.l x = restrict ρ f _ F.opens.r y ↔
      p.toLaurent = C c * T n * invert q.toLaurent := by
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨u,hu,rfl⟩ := hy
  have h := hu.restrict F.right_res.functions
  rw [e,mul_comm s (D.weight W),mul_assoc] at h
  exact (F.overlap.scalar_equal (b.meets i) hW (D.generator hW i) (D.top_mem hW i)
    (ht.restrict F.left_res.functions) h).trans
      ((b.from_left i t).equal_iff (hr.mul (b.from_right i u)))

theorem dimension (hW : 0 ≤ W) (e : D'.weight W = s * D.weight W) (hc : c ≠ 0)
    (hr : (b.quotient i).Represents s (C c * T n))
    [FiniteDimensional K (fieldH ρ f 0 (onComponent E O W i))] :
    (hDim ρ f 0 (onComponent E O W i) : ℤ) = max 0 (n+1) := by
  obtain ⟨p,hp⟩ := D.scalar_map hW i
  let m := p.comp (atOpen ρ f (onComponent E O W i) F.opens.U)
  have read (x : fieldH ρ f 0 (onComponent E O W i)) :
      D.Code W i (atOpen ρ f _ F.opens.U x) (m x) := hp _
  refine coefficient_count m ?_ n ?_ ?_
  · intro x y he
    apply F.detect_left (i := i) ⟨.inl (D.meets i),fun _ _ => b.meets i⟩ hW (D.meets i)
    exact ((read x).equal_iff (read y) hW).mpr he
  · intro x
    obtain ⟨q,hq⟩ := D'.codes W i (atOpen ρ f _ F.opens.V x)
    exact laurent_glue ((b.compatible (read x) hq hW e hr).mp (by rw [atOpen_res,atOpen_res]))
  · intro k hk
    obtain ⟨q,hq⟩ := laurent_monomial hc k hk
    obtain ⟨x,hx⟩ := D.realizes W i (Polynomial.X ^ k)
    obtain ⟨y,hy⟩ := D'.realizes W i q
    obtain ⟨z,hz,_⟩ := F.opens.descend (ρ := ρ) (f := f) (F := onComponent E O W i)
      x y ((b.compatible hx hy hW e hr).mpr hq)
    exact ⟨z,((read z).equal_iff hx hW).mp hz⟩

theorem degree_of_nonpos (o : ProjectiveLineRestrictions ρ f E M O 0)
    (hW : 0 ≤ W) (e : D'.weight W = s * D.weight W) (hc : c ≠ 0)
    (hr : (b.quotient i).Represents s (C c * T n)) (h : M.irow W i ≤ 0) :
    n = -M.irow W i := by
  letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O W i)) :=
    (components_finite_of_p1 ρ f E o W i hW).1
  have hd := (dimensions_of_p1 ρ f E o hW i).1
  rw [b.dimension hW e hc hr,Pi.zero_apply] at hd
  omega

theorem toOverlap (o : ProjectiveLineRestrictions ρ f E M O 0)
    (neg : ∀ i, M.entry i i ≤ -2)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) :
    Nonempty (AxisOverlap F M D D') := by
  choose r changeEq hr using b.ratios
  refine ⟨⟨b,r,changeEq,?_⟩⟩
  intro i k
  choose c n hc he using fun j => hr j i
  let u := fun j => F.overlap.ringData.j (r j)
  have rep (j : ι) : (b.quotient i).Represents (u j) (C (c j) * T (n j)) :=
    ⟨r j,rfl,he j⟩
  have h₁ : D'.weight (basisCycle i) = u i * D.weight (basisCycle i) := by
    rw [D'.single,D.single,changeEq,mul_comm]
  have hi := neg i
  have h₂ := b.degree_of_nonpos o (basis_nonneg i) h₁ (hc i) (rep i)
    (by rw [M.irow_basis_self]; omega)
  rw [M.irow_basis_self] at h₂
  have hk : M.entry i k ≤ 1 := by
    by_cases h : i = k
    · subst k
      omega
    by_cases e : 0 < M.entry i k
    · exact le_of_eq (by simpa only [Intersection.offWeight,if_neg h] using simple i k ⟨h,e⟩)
    · omega
  have hw : 0 ≤ bump (basisCycle i) k := by
    rw [bump_eq_add_basis]
    exact add_nonneg (basis_nonneg i) (basis_nonneg k)
  have h₃ : D'.weight (bump (basisCycle i) k) = u k * u i * D.weight (bump (basisCycle i) k) := by
    rw [D'.weight_step (basis_nonneg i),D.weight_step (basis_nonneg i),changeEq,h₁]
    unfold u
    ring
  have h₄ : (b.quotient i).Represents (u k * u i) (C (c k * c i) * T (n k + n i)) := by
    rw [map_mul,T_add,mul_mul_mul_comm]
    exact (rep k).mul (rep i)
  have h₅ := b.degree_of_nonpos o hw h₃ (mul_ne_zero (hc k) (hc i)) h₄
    (by rw [row_bump,M.irow_basis_self]; omega)
  rw [row_bump,M.irow_basis_self] at h₅
  have en : n k = -M.entry i k := by omega
  exact ⟨c k,hc k,by rw [← en]; exact he k⟩

end RationalPair.AxisTransition
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisTransition.compatible
#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisTransition.dimension
#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisTransition.degree_of_nonpos
#print axioms QHD.StacksBridge.OpenCech.RationalPair.AxisTransition.toOverlap
