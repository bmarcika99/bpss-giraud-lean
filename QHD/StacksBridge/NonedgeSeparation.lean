import QHD.StacksBridge.BranchScaling
import QHD.StacksBridge.BranchVisibility
import QHD.StacksBridge.ForestQuotient

/-! # Detecting disjoint components from the degree formula

For i ≠ j, forgetting the ideal of Eⱼ leaves the branch test at i
unchanged. If the intersection number is zero, a nonzero global section
of that restriction therefore gives a nonzero function on Eᵢ. The
one-dimensionality of H⁰ implies that the unit lifts. On both affines
this produces a Bézout identity in the two component ideals. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {r : Rows P H} {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    {i j : ι}

variable [O.IsCoherent] {M : Intersection ι}

theorem AffineFrame.Represents.coeff {c : AffineFrame ρ f B F r}
    {x : fieldSections ρ f (onComponent E F W i) U.val} {s : H}
    (h : c.Represents W i s x) (k : K) :
    c.Represents W i (k • s) (k • x) := by
  obtain ⟨p,hp,hx⟩ := h
  let z : fieldSections ρ f (twisted E F W) U.val := p
  have he : projectBranch ρ f E F W i U.val z = x := hx
  refine ⟨k • z,?_,?_⟩
  · exact (map_smul (c.rep W) k z).trans (congrArg (fun t : H => k • t) hp)
  · exact (map_smul (projectBranch ρ f E F W i U.val) k z).trans
      (congrArg (fun t : fieldSections ρ f (onComponent E F W i) U.val => k • t) he)

namespace FramedOpen
variable (D : FramedOpen ρ f E O S L atlas U)

/-- A rational function from the j-th multiple really belongs to the
j-th ideal of the ambient affine. -/
theorem ideal_rep {x : Γ(onComponent E O (basisCycle j) i,U.val)} {s : H}
    (hs : D.functions.Represents (basisCycle j) i s x) :
    ∃ b ∈ (E j).ideal U, D.ringData.j b = s := by
  rw [← ideal_basis E j]
  apply (D.ringData.compute (basis_nonneg j) s).mpr
  intro p
  have h := hs.fits (basis_nonneg j) p true
  rw [Places.volume_apply] at h
  exact h

theorem scalar_rep (i : ι) (b : Γ(X,U.val)) :
    ∃ y : Γ(onComponent E O 0 i,U.val), D.functions.Represents 0 i (D.ringData.j b) y := by
  obtain ⟨z,hz⟩ := at_zero_onto E O U (D.unit.symm b)
  refine ⟨_,z,?_,rfl⟩
  rw [D.function_rep,hz,D.unit.apply_symm_apply]

theorem one_rep (i : ι) :
    ∃ y : Γ(onComponent E O 0 i,U.val), D.functions.Represents 0 i 1 y := by
  simpa only [map_one] using D.scalar_rep i 1

/-- Drop the multiple without changing the rational representative. -/
theorem forget_rep (j i : ι) (x : Γ(onComponent E O (basisCycle j) i,U.val)) :
    ∃ (s : H) (y : Γ(onComponent E O 0 i,U.val)),
      D.functions.Represents (basisCycle j) i s x ∧ D.functions.Represents 0 i s y := by
  obtain ⟨s,hs⟩ := D.functions.representative _ i x
  obtain ⟨b,_,rfl⟩ := D.ideal_rep hs
  obtain ⟨y,hy⟩ := D.scalar_rep i b
  exact ⟨_,y,hs,hy⟩

theorem same_test (ne : i ≠ j) {s t : H}
    {x x' : Γ(onComponent E O (basisCycle j) i,U.val)}
    {y y' : Γ(onComponent E O 0 i,U.val)}
    (hx : D.functions.Represents (basisCycle j) i s x)
    (hy : D.functions.Represents 0 i s y)
    (hx' : D.functions.Represents (basisCycle j) i t x')
    (hy' : D.functions.Represents 0 i t y') : x = x' ↔ y = y' := by
  rw [hx.eq_iff hx' (basis_nonneg j),hy.eq_iff hy' le_rfl,basisCycle_other ne,Pi.zero_apply]

theorem comaximal_of_unit {s : H} {x : Γ(onComponent E O (basisCycle j) i,U.val)}
    {y : Γ(onComponent E O 0 i,U.val)}
    (hx : D.functions.Represents (basisCycle j) i s x)
    (hy : D.functions.Represents 0 i s y) (hu : D.functions.Represents 0 i 1 y) :
    (E i).ideal U ⊔ (E j).ideal U = ⊤ := by
  obtain ⟨b,hb,rfl⟩ := D.ideal_rep hx
  have h : 1 - b ∈ (E i).ideal U := by
    have test : ∀ p : D.ringData.places.Point,
        D.ringData.places.factor (basisCycle i) p * D.ringData.j (1-b) ∈
          (D.ringData.places.chart p).R := by
      intro p
      by_cases he : D.ringData.places.order (basisCycle i) p = 0
      · rw [Places.factor,he,zpow_zero,inv_one,one_mul]
        exact D.ringData.normal.regular _ p
      rcases p with k|t
      · have hk : k.val = i := by
          by_contra hn
          exact he (basisCycle_other hn)
        obtain ⟨k,hk'⟩ := k
        change k = i at hk
        subst k
        let p : D.ringData.places.Point := .inl ⟨i,hk'⟩
        have h₀ := (hu.eq_iff hy le_rfl).mp rfl hk' true
        have hv : Rows.volume P (atlas.branch i).chart true (1 - D.ringData.j b) =
            1 - D.ringData.j b := Places.volume_apply D.ringData.places p true _
        rw [hv,Pi.zero_apply,zero_add] at h₀
        change ((atlas.branch i).chart.x ^ basisCycle i i)⁻¹ * D.ringData.j (1-b) ∈
          (atlas.branch i).chart.R
        rw [map_sub,map_one,basisCycle_same]
        exact h₀
      · exact (he rfl).elim
    obtain ⟨a,ha,e⟩ := (D.ringData.compute (basis_nonneg i) _).mpr test
    rw [ideal_basis] at ha
    rwa [D.ringData.normal.injective e] at ha
  apply (Ideal.eq_top_iff_one _).mpr
  exact Submodule.mem_sup.mpr ⟨1-b,h,b,hb,sub_add_cancel _ _⟩

end FramedOpen

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

/-- Restrict the rational unit in the two charts. -/
theorem branch_unit (i : ι) :
    ∃ z : fieldH ρ f 0 (onComponent E O 0 i),
      C.left.functions.Represents 0 i 1 (atOpen ρ f _ C.opens.U z) ∧
      C.right.functions.Represents 0 i 1 (atOpen ρ f _ C.opens.V z) := by
  obtain ⟨x,hx⟩ := C.left.one_rep i
  obtain ⟨y,hy⟩ := C.right.one_rep i
  obtain ⟨z,hz,hz'⟩ := C.opens.descend (ρ := ρ) (f := f) (F := onComponent E O 0 i) x y
    ((hx.restrict C.left_res.functions).unique (hy.restrict C.right_res.functions))
  refine ⟨z,?_,?_⟩
  · rw [hz]; exact hx
  · rw [hz']; exact hy

private theorem unit_ideal (o : ProjectiveLineRestrictions ρ f E M O 0)
    (ne : i ≠ j) (hn : ¬ M.Adjacent i j) :
    (E i).ideal ⟨C.opens.U,C.opens.affineU⟩ ⊔ (E j).ideal ⟨C.opens.U,C.opens.affineU⟩ = ⊤ ∧
    (E i).ideal ⟨C.opens.V,C.opens.affineV⟩ ⊔ (E j).ideal ⟨C.opens.V,C.opens.affineV⟩ = ⊤ := by
  have he : M.entry i j = 0 :=
    le_antisymm (le_of_not_gt fun h => hn ⟨ne,h⟩) (M.offdiag i j ne)
  have row : M.irow (basisCycle j) i = 0 := by
    simp [Intersection.irow,basisCycle,mul_ite,he]
  have dim (T : ICycle ι) (hT : 0 ≤ T) (hr : M.irow T i = 0) :
      Module.finrank K (fieldH ρ f 0 (onComponent E O T i)) = 1 := by
    have d := (dimensions_of_p1 ρ f E o hT i).1
    rw [Pi.zero_apply,hr] at d
    change hDim ρ f 0 (onComponent E O T i) = 1
    omega
  letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O (basisCycle j) i)) :=
    (components_finite_of_p1 ρ f E o _ i (basis_nonneg j)).1
  letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O 0 i)) :=
    (components_finite_of_p1 ρ f E o 0 i le_rfl).1
  have hp : 0 < Module.finrank K (fieldH ρ f 0 (onComponent E O (basisCycle j) i)) := by
    rw [dim _ (basis_nonneg j) row]
    exact Nat.zero_lt_one
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  obtain ⟨s,u,hs,hu⟩ := C.left.forget_rep j i (atOpen ρ f _ C.opens.U x)
  obtain ⟨t,v,ht,hv⟩ := C.right.forget_rep j i (atOpen ρ f _ C.opens.V x)
  have compat := (C.overlap.same_test ne
    (hs.restrict C.left_res.functions) (hu.restrict C.left_res.functions)
    (ht.restrict C.right_res.functions) (hv.restrict C.right_res.functions)).mp
    ((atOpen_res ρ f _ C.opens.l x).trans (atOpen_res ρ f _ C.opens.r x).symm)
  obtain ⟨y,ey,fy⟩ := C.opens.descend (ρ := ρ) (f := f) (F := onComponent E O 0 i) u v compat
  have hy : y ≠ 0 := by
    intro hy
    apply hx
    apply C.opens.joint
    · rw [map_zero]
      rw [hy,map_zero] at ey
      exact (C.left.same_test ne hs hu (C.left.functions.represents_zero _ i)
        (C.left.functions.represents_zero _ i)).mpr ey.symm
    · rw [map_zero]
      rw [hy,map_zero] at fy
      exact (C.right.same_test ne ht hv (C.right.functions.represents_zero _ i)
        (C.right.functions.represents_zero _ i)).mpr fy.symm
  obtain ⟨z,hz,hz'⟩ := C.branch_unit i
  obtain ⟨k,hk⟩ := (finrank_eq_one_iff_of_ne_zero' (K := K) y hy).mp
    (dim 0 le_rfl (CycleDimensions.irow_origin M i)) z
  rw [← hk,map_smul,ey] at hz
  rw [← hk,map_smul,fy] at hz'
  exact ⟨C.left.comaximal_of_unit (hs.coeff k) (hu.coeff k) hz,
    C.right.comaximal_of_unit (ht.coeff k) (hv.coeff k) hz'⟩

include C in
/-- The nonincidence hypothesis follows even from the cohomology
comparison. No normal-crossing calculation is used. -/
theorem disjoint_of_restrictions (o : ProjectiveLineRestrictions ρ f E M O 0) :
    Forest.DisjointOffEdges E M := by
  intro i j ne hn
  obtain ⟨hu,hv⟩ := C.unit_ideal o ne hn
  let T : Bool → X.affineOpens
    | false => ⟨C.opens.U,C.opens.affineU⟩
    | true => ⟨C.opens.V,C.opens.affineV⟩
  have hc : ⨆ b, (T b).val = ⊤ := by
    apply top_unique
    rw [← C.opens.covers]
    exact sup_le (le_iSup (fun b => (T b).val) false) (le_iSup (fun b => (T b).val) true)
  rw [← Scheme.IdealSheafData.support_sup,Scheme.IdealSheafData.support_eq_bot_iff]
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top T hc
  intro b
  cases b
  · exact hu
  · exact hv

end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.comaximal_of_unit
#print axioms QHD.StacksBridge.OpenCech.RationalPair.disjoint_of_restrictions
