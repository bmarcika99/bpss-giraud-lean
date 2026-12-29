import QHD.StacksBridge.ZeroNormalization

/-!
# Sections on a nodal union from its normalization sequence

The middle sheaf is the sum of the pushes from the components. The
quotient is supported at the internal crossings. We use both orientations
of a crossing as tests on the same quotient. The fibre identification is
the identity for a line and swaps the two Euler coefficients for log
fields. The conclusions about sections follow from left exactness.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
  {X : Scheme.{u}} {E : ι → X.IdealSheafData} {M : Intersection ι} {z : RCycle ι}

structure NodeNormalization (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (M : Intersection ι) (z : RCycle ι) (P : X.Modules)
    (V : Type u) [AddCommGroup V] [Module K V] (flip : V → V) where
  branches : X.Modules
  nodes : X.Modules
  seq : NormalSequence (onCycle E P (beforeZeros M z) (zeroBlock M z)) branches nodes
  split : fieldH ρ f 0 branches ≃ₗ[K] (∀ i, branchSections ρ f E M z P i)
  value : ∀ i : ZeroVertex M z, ZeroVertex M z → branchSections ρ f E M z P i →ₗ[K] V
  test : ZeroVertex M z → ZeroVertex M z → fieldH ρ f 0 nodes →ₗ[K] V
  separate : ∀ w, (∀ i j : ZeroVertex M z, M.Adjacent i.val j.val → test i j w = 0) → w = 0
  difference : ∀ y, ∀ i j : ZeroVertex M z, M.Adjacent i.val j.val →
    test i j (fieldMap ρ f 0 seq.tangent y) =
      value i j (split y i) - flip (value j i (split y j))

namespace NodeNormalization

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {P : X.Modules}
  {V : Type u} [AddCommGroup V] [Module K V] {flip : V → V}
  (D : NodeNormalization ρ f E M z P V flip)

def restrict (i : ZeroVertex M z) :
    zeroSections ρ f E M z P →ₗ[K] branchSections ρ f E M z P i where
  toFun x := D.split (fieldMap ρ f 0 D.seq.normal x) i
  map_add' := by intros; simp only [map_add,Pi.add_apply]
  map_smul' := by
    intro k x
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply]

theorem detect (x y : zeroSections ρ f E M z P)
    (h : ∀ i, D.restrict i x = D.restrict i y) : x = y := by
  let C := ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero
  have hi : Function.Injective (fieldMap ρ f 0 D.seq.normal) :=
    cycle_cohomology_h0_injective f C D.seq.exactness
  exact hi (D.split.injective (funext h))

theorem exact_at_branches : LinearMap.range (fieldMap ρ f 0 D.seq.normal) =
    LinearMap.ker (fieldMap ρ f 0 D.seq.tangent) :=
  field_exact ρ f (ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero) D.seq.exactness 0

theorem agree (x : zeroSections ρ f E M z P) (i j : ZeroVertex M z)
    (e : M.Adjacent i.val j.val) :
    D.value i j (D.restrict i x) = flip (D.value j i (D.restrict j x)) := by
  have h : fieldMap ρ f 0 D.seq.normal x ∈ LinearMap.range (fieldMap ρ f 0 D.seq.normal) :=
    LinearMap.mem_range.mpr ⟨x,rfl⟩
  rw [D.exact_at_branches,LinearMap.mem_ker] at h
  have he := D.difference (fieldMap ρ f 0 D.seq.normal x) i j e
  rw [h,map_zero] at he
  exact sub_eq_zero.mp he.symm

theorem glue (y : ∀ i, branchSections ρ f E M z P i)
    (h : ∀ i j : ZeroVertex M z, M.Adjacent i.val j.val →
      D.value i j (y i) = flip (D.value j i (y j))) :
    ∃ x, ∀ i, D.restrict i x = y i := by
  have he : D.split.symm y ∈ LinearMap.range (fieldMap ρ f 0 D.seq.normal) := by
    rw [D.exact_at_branches,LinearMap.mem_ker]
    apply D.separate
    intro i j e
    rw [D.difference _ i j e,D.split.apply_symm_apply,h i j e,sub_self]
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp he
  exact ⟨x,fun i => congrFun ((congrArg D.split hx).trans (D.split.apply_symm_apply y)) i⟩

end NodeNormalization
end QHD.StacksBridge

#print axioms QHD.StacksBridge.NodeNormalization.detect
#print axioms QHD.StacksBridge.NodeNormalization.agree
#print axioms QHD.StacksBridge.NodeNormalization.glue
