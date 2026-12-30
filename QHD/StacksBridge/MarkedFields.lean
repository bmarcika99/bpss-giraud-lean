import QHD.Log.FieldSymbols
import QHD.Log.FiniteEndpoints
import QHD.StacksBridge.ForestMarks
import QHD.StacksBridge.NodeKernel
import QHD.Geometry.ZeroBoundary

/-! Construct both existing comparison objects from affine polynomial
readings of the fields. There is no input map on the tangent line or
the structure sheaf, nor a choice of endpoint sections. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Algebra QHD.Log
open OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}

structure FieldCharts (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (M : Intersection ι) (z : RCycle ι) (t : ComponentSequences E O S L) where
  mark : ι → ι → K
  distinct : ∀ i, Set.InjOn (mark i) (↑(M.neighbors i) : Set ι)
  scale : ι → ι → Kˣ
  core : ∀ i, PolynomialField (fieldMap ρ f 0 (t 0 i le_rfl).normal) 0 (M.entry i i)
  twist : ∀ i : ZeroVertex M z, PolynomialField (fieldMap ρ f 0 (branchSequence t i).normal)
    (-M.irow (beforeZeros M z) i.val) (M.entry i.val i.val)

variable {z : RCycle ι} {t : ComponentSequences E O S L} {C : Cover X}

namespace FieldCharts

variable (D : FieldCharts ρ f M z t)

def value (i j : ZeroVertex M z) : branchSections ρ f E M z S i →ₗ[K] K × K :=
  (D.scale i.val j.val : K) • (D.twist i).fibre (D.mark i.val j.val)

theorem value_apply (i j : ZeroVertex M z) (x : branchSections ρ f E M z S i) :
    D.value i j x =
      ((D.scale i.val j.val : K) * ((D.twist i).B x).eval (D.mark i.val j.val),
       (D.scale i.val j.val : K) * ((D.twist i).A x).derivative.eval (D.mark i.val j.val)) :=
  rfl

structure CompatibleAt (C : Cover X) : Prop where
  core_log : ∀ i j, M.Adjacent i j → ∀ x, ((D.core i).A x).eval (D.mark i j) = 0
  twist_log : ∀ (i : ZeroVertex M z) j, M.Adjacent i.val j → ∀ x,
    ((D.twist i).A x).eval (D.mark i.val j) = 0
  core_edge : ∀ i j, CoreEdge M i j →
    Forest.Shared C ρ f E S 0 i j
      (fun x => ((D.core i).fibre (D.mark i j) x).2)
      (fun y => ((D.core j).fibre (D.mark j i) y).1)
  twist_edge : ∀ i j : ZeroVertex M z, M.Adjacent i.val j.val →
    Forest.Shared C ρ f E S (beforeZeros M z) i.val j.val
      (fun x => (D.value i j x).1) (fun y => (D.value j i y).2)

variable (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M))

include o in
private theorem normal_dimension (hW : 0 ≤ W) (i : ι) :
    (Module.finrank K (fieldH ρ f 0 (onComponent E O W i)) : ℤ) =
      max 0 (-M.irow W i + 1) := by
  have h := (dimensions_of_p1 ρ f E o hW i).1
  rw [Pi.zero_apply,zero_sub] at h
  exact h

private theorem normal_injective (s : NormalSequence O S L) :
    Function.Injective (fieldMap ρ f 0 s.normal) :=
  cycle_cohomology_h0_injective f (ShortComplex.mk s.normal s.tangent s.zero) s.exactness

def coreCharts (o : ProjectiveLineRestrictions ρ f E M O 0) (h : D.CompatibleAt C)
    (neg : ∀ i, M.entry i i ≤ -2) : CoreCharts ρ f M t C where
  ev i j := (D.core i).fibre (D.mark i j)
  unitNormal := by
    intro i _
    letI := (components_finite_of_p1 ρ f E o 0 i le_rfl).1
    have d := normal_dimension o (W := 0) le_rfl i
    rw [CycleDimensions.irow_origin,neg_zero] at d
    obtain ⟨y,hy⟩ := (D.core i).exists_one (normal_injective (t 0 i le_rfl)) d (by omega)
    refine ⟨y,?_⟩
    intro j _
    rw [PolynomialField.fibre_apply,hy,(D.core i).vertical]
    simp
  reading := by
    intro i j k _ hj hk ne
    have diff : D.mark i j ≠ D.mark i k := fun he => ne (D.distinct i
      ((M.mem_neighbors i j).mpr hj) ((M.mem_neighbors i k).mpr hk) he)
    have he := neg i
    exact (D.core i).chain (by omega) diff (h.core_log i j hj) (h.core_log i k hk)
  endpoints := by
    intro i j k _ hj hk ne
    have diff : D.mark i j ≠ D.mark i k := fun he => ne (D.distinct i
      ((M.mem_neighbors i j).mpr hj) ((M.mem_neighbors i k).mpr hk) he)
    have he := neg i
    exact (D.core i).chain_endpoints (by omega) diff (h.core_log i j hj) (h.core_log i k hk)
  edge := h.core_edge

include o l in
theorem line_symbols (h : D.CompatibleAt C) (hz : M.IsAnticanonical z) (i : ZeroVertex M z) :
    ∃ (p : branchSections ρ f E M z L i →ₗ[K] Polynomial K)
      (g : ι → branchSections ρ f E M z L i →ₗ[K] Polynomial K),
      Function.Injective p ∧ (∀ x, p (tangentProjection ρ f t i x) = (D.twist i).A x) ∧
      ∀ j ∈ M.neighbors i.val, ∀ y, p y =
        (Polynomial.X - Polynomial.C (D.mark i.val j)) * g j y := by
  have hw := beforeZeros_nonneg M z
  letI := (components_finite_of_p1 ρ f E o _ i.val hw).1
  letI := (components_finite_of_p1 ρ f E l _ i.val hw).1
  let s := branchSequence t i
  have hex : LinearMap.range (fieldMap ρ f 0 s.normal) =
      LinearMap.ker (fieldMap ρ f 0 s.tangent) :=
    field_exact ρ f (ShortComplex.mk s.normal s.tangent s.zero) s.exactness 0
  have ht : Module.finrank K (branchSections ρ f E M z L i) ≤ 1 := by
    have hd := (dimensions_of_p1 ρ f E l hw i.val).1
    have hle := zero_degree_le hz i.property
    change hDim ρ f 0 (onComponent E L (beforeZeros M z) i.val) ≤ 1
    omega
  exact (D.twist i).symbols (tangentProjection ρ f t i) (normal_injective s)
    (normal_dimension o hw i.val) hex ht (M.neighbors i.val) (D.mark i.val)
    (fun j hj => h.twist_log i j ((M.mem_neighbors i.val j).mp hj))

include o in
theorem zeroAt [O.IsCoherent] [S.IsCoherent] (B : RationalPair ρ f E O S L atlas)
    (h : D.CompatibleAt B.opens) (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (i j : ZeroVertex M z) (e : M.Adjacent i.val j.val) :
    Forest.ZeroAt B.opens ρ f E O (beforeZeros M z) i.val j.val
      (fun w => (D.value i j (fieldMap ρ f 0 (branchSequence t i).normal w)).1) := by
  have one : M.entry i.val j.val = 1 := by
    simpa only [offWeight,if_neg e.1] using simple i.val j.val e
  have hw := beforeZeros_nonneg M z
  letI := (components_finite_of_p1 ρ f E o _ i.val hw).1
  refine B.zeroAt_of_shared o hw e.1 one (branchSequence t i).normal
    ((LinearMap.fst K K K).comp (D.value i j)) ((LinearMap.snd K K K).comp (D.value j i))
    (h.twist_edge i j e) ?_
  intro hp
  obtain ⟨w,hw'⟩ := (D.twist i).exists_one (normal_injective (branchSequence t i))
    (normal_dimension o hw i.val) hp
  refine ⟨w,?_⟩
  change (D.value i j (fieldMap ρ f 0 (branchSequence t i).normal w)).1 ≠ 0
  rw [value_apply,hw']
  simpa only [Polynomial.eval_one,mul_one] using (D.scale i.val j.val).ne_zero

def forestMarks [O.IsCoherent] [S.IsCoherent] (B : RationalPair ρ f E O S L atlas)
    (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (h : D.CompatibleAt B.opens) (hz : M.IsAnticanonical z)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) :
    ForestMarks ρ f M z t B.opens := by
  classical
  choose p g hp eq fac using D.line_symbols o l h hz
  refine
    { value := D.value
      mark := D.mark
      distinct := fun i => D.distinct i.val
      scale := D.scale
      tangent := p
      normal := fun i => (D.twist i).B
      faithful := hp
      euler := g
      parameter := fun i j e => fac i j ((M.mem_neighbors i.val j).mpr e)
      overlap := ?_
      eulerFibre := ?_
      edge := h.twist_edge
      vanishing := D.zeroAt o B h simple }
  · intro i x
    rw [eq i x]
    exact (D.twist i).overlap x
  · intro i j e x
    rw [value_apply,← eq i x,fac i j.val ((M.mem_neighbors i.val j.val).mpr e),
      Polynomial.derivative_mul]
    simp

end FieldCharts
end QHD.StacksBridge

#print axioms QHD.StacksBridge.FieldCharts.coreCharts
#print axioms QHD.StacksBridge.FieldCharts.line_symbols
#print axioms QHD.StacksBridge.FieldCharts.zeroAt
#print axioms QHD.StacksBridge.FieldCharts.forestMarks
