import QHD.StacksBridge.ComponentCohomology
import QHD.Geometry.LogSections

/-!
Comparison on the reduced zero-residue block by normalization.
Once the tangent sections vanish, each restriction comes from a normal
section. At a crossing its normal value is the other branch's tangent
value, hence zero. A tuple of normal sections with zero values on both
sides of each crossing glues to a section of the twisted structure sheaf.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Algebra

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {A K : Type u} [CommRing A] [Field K] {X : Scheme.{u}}
variable (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)
variable (M : Intersection ι) (z : RCycle ι)

abbrev ZeroVertex := {i : ι // 0 < zeroBlock M z i}

abbrev zeroSections (F : X.Modules) :=
  fieldH ρ f 0 (onCycle E F (beforeZeros M z) (zeroBlock M z))

abbrev branchSections (F : X.Modules) (i : ZeroVertex M z) :=
  fieldH ρ f 0 (onComponent E F (beforeZeros M z) i.val)

variable {E M z} {O S L : X.Modules}

abbrev branchSequence (t : ComponentSequences E O S L) (i : ZeroVertex M z) :=
  t (beforeZeros M z) i.val (beforeZeros_nonneg M z)

/-- The input about normalization consists of joint detection on the
components, the branch coordinates, the crossing rule and gluing for
tuples zero at all internal nodes. Values use any fixed frame at a node. -/
structure ZeroNormalization (t : ComponentSequences E O S L) (M : Intersection ι)
    (z : RCycle ι) (Z : ZeroCoordinates M z K (zeroSections ρ f E M z S)) where
  restrictS : ∀ i : ZeroVertex M z,
    zeroSections ρ f E M z S →ₗ[K] branchSections ρ f E M z S i
  restrictO : ∀ i : ZeroVertex M z,
    zeroSections ρ f E M z O →ₗ[K] branchSections ρ f E M z O i
  detect : ∀ x y, (∀ i, restrictS i x = restrictS i y) → x = y
  project : ∀ x (i : ZeroVertex M z), Z.tangent x i.val = 0 →
    fieldMap ρ f 0 (branchSequence t i).tangent (restrictS i x) = 0
  value : ∀ i : ZeroVertex M z, ZeroVertex M z → branchSections ρ f E M z O i →ₗ[K] K
  crossing : ∀ x (i j : ZeroVertex M z), M.Adjacent i.val j.val → ∀ y,
    fieldMap ρ f 0 (branchSequence t i).normal y = restrictS i x →
    Z.tangent x j.val = 0 → value i j y = 0
  glue : ∀ y : (∀ i, branchSections ρ f E M z O i),
    (∀ i j : ZeroVertex M z, M.Adjacent i.val j.val → value i j (y i) = 0) →
      ∃ w, ∀ i, restrictO i w = y i

variable {ρ f} {t : ComponentSequences E O S L}
  {Z : ZeroCoordinates M z K (zeroSections ρ f E M z S)}

theorem ZeroNormalization.bound_of_vanish (A₀ : ZeroNormalization ρ f t M z Z)
    (vanishing : ∀ x i, Z.tangent x i = 0)
    [FiniteDimensional K (zeroSections ρ f E M z S)]
    [FiniteDimensional K (zeroSections ρ f E M z O)] :
    Module.finrank K (zeroSections ρ f E M z S) ≤ Module.finrank K (zeroSections ρ f E M z O) := by
  let a : zeroSections ρ f E M z S →ₗ[K] (∀ i, branchSections ρ f E M z S i) :=
    LinearMap.pi A₀.restrictS
  let b : zeroSections ρ f E M z O →ₗ[K] (∀ i, branchSections ρ f E M z S i) :=
    LinearMap.pi (fun i => (fieldMap ρ f 0 (branchSequence t i).normal).comp (A₀.restrictO i))
  refine dim_le_of_matching a b (fun x y h => A₀.detect x y (fun i => congrFun h i)) ?_
  intro x
  have vanish := vanishing x
  have existsNormal : ∀ i : ZeroVertex M z, ∃ y,
      fieldMap ρ f 0 (branchSequence t i).normal y = A₀.restrictS i x := by
    intro i
    let s := branchSequence t i
    have e : ExactAt (fieldMap ρ f 0 s.normal) (fieldMap ρ f 0 s.tangent) :=
      field_exact ρ f (ShortComplex.mk s.normal s.tangent s.zero) s.exactness 0
    have h : A₀.restrictS i x ∈ LinearMap.ker (fieldMap ρ f 0 s.tangent) :=
      LinearMap.mem_ker.mpr (A₀.project x i (vanish i.val))
    unfold ExactAt at e
    rw [← e] at h
    exact LinearMap.mem_range.mp h
  choose y hy using existsNormal
  obtain ⟨w,hw⟩ := A₀.glue y (fun i j e =>
    A₀.crossing x i j e (y i) (hy i) (vanish j.val))
  refine ⟨w, ?_⟩
  funext i
  change fieldMap ρ f 0 (branchSequence t i).normal (A₀.restrictO i w) = A₀.restrictS i x
  rw [hw]
  exact hy i

theorem ZeroNormalization.bound [Algebra ℚ K] (A₀ : ZeroNormalization ρ f t M z Z)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (forest : LeafPeelable M.Adjacent)
    [FiniteDimensional K (zeroSections ρ f E M z S)]
    [FiniteDimensional K (zeroSections ρ f E M z O)] :
    Module.finrank K (zeroSections ρ f E M z S) ≤ Module.finrank K (zeroSections ρ f E M z O) := by
  exact A₀.bound_of_vanish (Z.vanish simple forest)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.ZeroNormalization.bound
