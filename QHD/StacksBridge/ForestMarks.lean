import QHD.StacksBridge.CrossingValues
import QHD.StacksBridge.MarkedBranches

/-! # Marked coordinates with intrinsic restriction to the zero block

This specializes the polynomial argument of MarkedBranches to the
actual component quotient arrows. The two normalization sequences
and the value map for the line have been removed from the inputs.
The line value is the first coordinate of the normal inclusion. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Algebra QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
  {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}

open OpenCech

structure ForestMarks (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (M : Intersection ι) (z : RCycle ι) (t : ComponentSequences E O S L) (C : Cover X) where
  value : ∀ i : ZeroVertex M z, ZeroVertex M z →
    branchSections ρ f E M z S i →ₗ[K] K × K
  mark : ι → ι → K
  distinct : ∀ i : ZeroVertex M z, Set.InjOn (mark i.val) (↑(M.neighbors i.val) : Set ι)
  scale : ι → ι → Kˣ
  tangent : ∀ i : ZeroVertex M z, branchSections ρ f E M z L i →ₗ[K] Polynomial K
  normal : ∀ i : ZeroVertex M z, branchSections ρ f E M z S i →ₗ[K] Polynomial K
  faithful : ∀ i, Function.Injective (tangent i)
  euler : ∀ i : ZeroVertex M z, ι → branchSections ρ f E M z L i →ₗ[K] Polynomial K
  parameter : ∀ (i : ZeroVertex M z) j, M.Adjacent i.val j → ∀ y, tangent i y =
    (Polynomial.X - Polynomial.C (mark i.val j)) * euler i j y
  overlap : ∀ (i : ZeroVertex M z) y,
    ConormalOverlap (-M.irow (beforeZeros M z) i.val) (M.entry i.val i.val)
      (tangent i (tangentProjection ρ f t i y)) (normal i y)
  eulerFibre : ∀ i j : ZeroVertex M z, M.Adjacent i.val j.val → ∀ y,
    value i j y =
      ((scale i.val j.val : K) * (normal i y).eval (mark i.val j.val),
       (scale i.val j.val : K) *
        (euler i j.val (tangentProjection ρ f t i y)).eval (mark i.val j.val))
  edge : ∀ i j : ZeroVertex M z, M.Adjacent i.val j.val →
    Forest.Shared C ρ f E S (beforeZeros M z) i.val j.val
      (fun x => (value i j x).1) (fun y => (value j i y).2)
  vanishing : ∀ i j : ZeroVertex M z, M.Adjacent i.val j.val →
    Forest.ZeroAt C ρ f E O (beforeZeros M z) i.val j.val
      (fun w => (value i j (fieldMap ρ f 0 (branchSequence t i).normal w)).1)

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι} {z : RCycle ι}
    {t : ComponentSequences E O S L} {C : Cover X} [S.IsCoherent]

namespace ForestMarks

variable (D : ForestMarks ρ f M z t C)

abbrev part (_D : ForestMarks ρ f M z t C) (i : ZeroVertex M z) :=
  Forest.read ρ f E S (beforeZeros M z) (Forest.zero_reduced M z) i

def lineValue (i j : ZeroVertex M z) : branchSections ρ f E M z O i →ₗ[K] K :=
  (LinearMap.fst K K K).comp ((D.value i j).comp
    (fieldMap ρ f 0 (branchSequence t i).normal))

theorem shared [Algebra ℚ K] (x : zeroSections ρ f E M z S) (i j : ZeroVertex M z)
    (e : M.Adjacent i.val j.val) :
    (D.value i j (D.part i x)).1 = (D.value j i (D.part j x)).2 :=
  (D.edge i j e).equal (Forest.match_read C (Forest.zero_reduced M z) x i j)

theorem logarithmic (i : ZeroVertex M z) (y : branchSections ρ f E M z L i) (j : ι)
    (e : M.Adjacent i.val j) : (D.tangent i y).eval (D.mark i.val j) = 0 := by
  rw [D.parameter i j e]
  simp

/-- The tangential Euler value is the first derivative, since the
ordinary coefficient is the local parameter times the Euler coefficient. -/
theorem fibre (i j : ZeroVertex M z) (e : M.Adjacent i.val j.val)
    (y : branchSections ρ f E M z S i) :
    D.value i j y =
      ((D.scale i.val j.val : K) * (D.normal i y).eval (D.mark i.val j.val),
       (D.scale i.val j.val : K) *
        (D.tangent i (tangentProjection ρ f t i y)).derivative.eval (D.mark i.val j.val)) := by
  rw [D.eulerFibre i j e,D.parameter i j.val e,Polynomial.derivative_mul]
  simp

theorem tangentRegular (i : ZeroVertex M z) (y : branchSections ρ f E M z S i) :
    AtInfinity (tangentWeight M z i.val) (D.tangent i (tangentProjection ρ f t i y)) := by
  rw [tangentWeight,show 2 - M.irow (beforeZeros M z) i.val =
    -M.irow (beforeZeros M z) i.val + 2 by ring]
  exact (D.overlap i y).regularity.1

theorem normalRegular (i : ZeroVertex M z) (y : branchSections ρ f E M z S i) :
    AtInfinity (tangentWeight M z i.val - 1)
      (Polynomial.X * D.normal i y - Polynomial.C (M.entry i.val i.val : K) *
        D.tangent i (tangentProjection ρ f t i y)) := by
  rw [tangentWeight,show 2 - M.irow (beforeZeros M z) i.val - 1 =
    -M.irow (beforeZeros M z) i.val + 1 by ring]
  exact (D.overlap i y).regularity.2

/-- Extend by zero off the block to use the graph-indexed interpolation lemmas. -/
def along (i : ι) : zeroSections ρ f E M z S →ₗ[K] Polynomial K :=
  if hi : 0 < zeroBlock M z i then
    (D.tangent ⟨i,hi⟩).comp ((tangentProjection ρ f t (M := M) (z := z) ⟨i,hi⟩).comp (D.part ⟨i,hi⟩))
  else 0

def across (i : ι) : zeroSections ρ f E M z S →ₗ[K] Polynomial K :=
  if hi : 0 < zeroBlock M z i then (D.normal ⟨i,hi⟩).comp (D.part ⟨i,hi⟩)
  else 0

def tau : zeroSections ρ f E M z S →ₗ[K] (ι → K) :=
  LinearMap.pi fun i => (Polynomial.lcoeff K (M.neighbors i).card).comp (D.along i)

def frameRatio (i j : ι) : K := (D.scale j i : K) / (D.scale i j : K)

theorem along_apply (i : ZeroVertex M z) (x : zeroSections ρ f E M z S) :
    D.along i.val x = D.tangent i (tangentProjection ρ f t i (D.part i x)) := by
  rw [along,dif_pos i.property] <;> rfl

theorem across_apply (i : ZeroVertex M z) (x : zeroSections ρ f E M z S) :
    D.across i.val x = D.normal i (D.part i x) := by
  rw [across,dif_pos i.property] <;> rfl

theorem tau_apply (x : zeroSections ρ f E M z S) (i : ι) :
    D.tau x i = (D.along i x).coeff (M.neighbors i).card := rfl

theorem reciprocal (i j : ι) : D.frameRatio i j * D.frameRatio j i = 1 := by
  have ha := (D.scale i j).ne_zero
  have hb := (D.scale j i).ne_zero
  unfold frameRatio
  field_simp

theorem agree [Algebra ℚ K] (x : zeroSections ρ f E M z S) (i j : ZeroVertex M z)
    (e : M.Adjacent i.val j.val) :
    (D.across i.val x).eval (D.mark i.val j.val) =
      D.frameRatio i.val j.val * (D.along j.val x).derivative.eval (D.mark j.val i.val) := by
  have h := D.shared x i j e
  rw [D.fibre i j e,D.fibre j i (M.adjacent_symm e)] at h
  rw [D.across_apply i,D.along_apply j]
  unfold frameRatio
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (D.scale i.val j.val).ne_zero).mpr
  rw [mul_comm]
  exact h

theorem crossing [Algebra ℚ K] (x : zeroSections ρ f E M z S) (i j : ZeroVertex M z)
    (e : M.Adjacent i.val j.val) (w : branchSections ρ f E M z O i)
    (hw : fieldMap ρ f 0 (branchSequence t i).normal w = D.part i x)
    (hz : D.along j.val x = 0) : D.lineValue i j w = 0 := by
  change (D.value i j (fieldMap ρ f 0 (branchSequence t i).normal w)).1 = 0
  rw [hw,D.shared x i j e,D.fibre j i (M.adjacent_symm e)]
  rw [D.along_apply j] at hz
  change (D.scale j.val i.val : K) *
    (D.tangent j (tangentProjection ρ f t j (D.part j x))).derivative.eval
      (D.mark j.val i.val) = 0
  rw [hz] <;> simp

end ForestMarks
end QHD.StacksBridge

#print axioms QHD.StacksBridge.ForestMarks.shared
#print axioms QHD.StacksBridge.ForestMarks.agree
#print axioms QHD.StacksBridge.ForestMarks.crossing
