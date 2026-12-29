import QHD.StacksBridge.BranchLinearity
import QHD.StacksBridge.AffineResidueTests

/-! # Rational multipliers on the component quotient

A rational coefficient carrying the local lattices for W into those for D
acts on the affine sections of the two actual cokernels. The extra order
at the chosen branch is preserved. No lift of a quotient section is fixed
in the statement of the action. -/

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
    {O S L F : X.Modules} {W D : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {r : Rows P H} {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    {i j : ι}

namespace AffineFrame

variable (c : AffineFrame ρ f B F r)

/-- A representative in the common rational coordinate. -/
def Represents (W : ICycle ι) (i : ι) (z : H) (x : Γ(onComponent E F W i,U.val)) : Prop :=
  ∃ t : Γ(twisted E F W,U.val), c.rep W t = z ∧ (branchπ E F W i).app U.val t = x

variable {c} {x y : Γ(onComponent E F W i,U.val)} {s t : H}

theorem Represents.unique (h : c.Represents W i s x) (k : c.Represents W i s y) : x = y := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact congrArg ((branchπ E F W i).app U.val) (c.inj W (hp.trans hq.symm))

theorem Represents.add (h : c.Represents W i s x) (k : c.Represents W i t y) :
    c.Represents W i (s + t) (x + y) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact ⟨p + q,map_add (c.rep W) p q,map_add ((branchπ E F W i).app U.val).hom p q⟩

theorem Represents.smul (h : c.Represents W i s x) (b : Γ(X,U.val)) :
    c.Represents W i (B.j b * s) (b • x) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨b • p,c.rep_smul_ring W b p,Scheme.Modules.Hom.app_smul (branchπ E F W i) b p⟩

theorem represents_zero (c : AffineFrame ρ f B F r) (W : ICycle ι) (i : ι) :
    c.Represents W i 0 0 :=
  ⟨0,map_zero (c.rep W),map_zero ((branchπ E F W i).app U.val).hom⟩

theorem represents_sum {α : Type*} (T : Finset α) (z : α → H)
    (b : α → Γ(onComponent E F W i,U.val))
    (h : ∀ k, c.Represents W i (z k) (b k)) :
    c.Represents W i (∑ k ∈ T, z k) (∑ k ∈ T, b k) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using c.represents_zero W i
  | @insert k T hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk]
    exact (h k).add ih

theorem Represents.restrict {d : AffineFrame ρ f B' F r} {l : U'.val ≤ U.val}
    (h : c.Represents W i s x) (e : Compatible l c d) :
    d.Represents W i s (res (onComponent E F W i) l x) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨res (twisted E F W) l p,e.twist W p,app_res (branchπ E F W i) l p⟩

variable [F.IsCoherent]

theorem representative (c : AffineFrame ρ f B F r) (W : ICycle ι) (i : ι)
    (x : Γ(onComponent E F W i,U.val)) : ∃ s, c.Represents W i s x := by
  obtain ⟨p,hp⟩ := projectBranch_onto ρ f E F W i U x
  exact ⟨_,p,rfl,hp⟩

theorem Represents.fits (h : c.Represents W i s x) (hW : 0 ≤ W) :
    B.places.fits r W s := by
  obtain ⟨p,hp,_⟩ := h
  exact (c.range_iff hW _).mp ⟨p,hp⟩

theorem Represents.eq_iff (h : c.Represents W i s x) (k : c.Represents W i t y)
    (hW : 0 ≤ W) :
    x = y ↔ (B.places.meets i →
      Rows.test r (atlas.branch i).chart (W i + 1) (s - t)) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := k
  exact c.branch_eq_iff hW i p q

end AffineFrame

namespace AffineRingData

/-- At every place the ratio of the two normalized lattices is regular. -/
def Allows (B : AffineRingData E atlas U) (W D : ICycle ι) (s : H) : Prop :=
  ∀ p : B.places.Point, ∃ d ∈ (B.places.chart p).R,
    B.places.factor D p * s = d * B.places.factor W p

variable {s z : H}

theorem Allows.fits (h : B.Allows W D s) (hz : B.places.fits r W z) :
    B.places.fits r D (s * z) := by
  intro p b
  obtain ⟨d,hd,e⟩ := h p
  have sm : r (B.places.chart p) b (s * z) = s * r (B.places.chart p) b z :=
    map_smul (r (B.places.chart p) b) s z
  rw [sm,← mul_assoc,e,mul_assoc]
  exact (B.places.chart p).R.mul_mem hd (hz p b)

theorem Allows.step (h : B.Allows W D s) (hi : B.places.meets i)
    (hz : Rows.test r (atlas.branch i).chart (W i + 1) z) :
    Rows.test r (atlas.branch i).chart (D i + 1) (s * z) := by
  let C := (atlas.branch i).chart
  obtain ⟨d,hd,e⟩ := h (.inl ⟨i,hi⟩)
  change (C.x ^ D i)⁻¹ * s = d * (C.x ^ W i)⁻¹ at e
  intro b
  have sm : r C b (s * z) = s * r C b z := map_smul (r C b) s z
  change (C.x ^ (D i + 1))⁻¹ * r C b (s * z) ∈ C.R
  rw [sm,show (C.x ^ (D i + 1))⁻¹ * (s * r C b z) =
      d * ((C.x ^ (W i + 1))⁻¹ * r C b z) by
        rw [zpow_add₀ C.hx,zpow_add₀ C.hx,mul_inv_rev,mul_inv_rev]
        calc
          _ = (C.x ^ (1 : ℤ))⁻¹ * ((C.x ^ D i)⁻¹ * s) * r C b z := by ring
          _ = _ := by rw [e]; ring]
  exact C.R.mul_mem hd (hz b)

end AffineRingData

namespace AffineFrame

variable (c : AffineFrame ρ f B F r) [F.IsCoherent] {s : H}

/-- This linear map is characterized on *every* representative. -/
theorem scaling (hW : 0 ≤ W) (hD : 0 ≤ D) (i : ι) (h : B.Allows W D s) :
    ∃ m : Γ(onComponent E F W i,U.val) →ₗ[Γ(X,U.val)] Γ(onComponent E F D i,U.val),
      ∀ z x, c.Represents W i z x → c.Represents D i (s * z) (m x) := by
  have act (x : Γ(onComponent E F W i,U.val)) :
      ∃ y : Γ(onComponent E F D i,U.val),
        ∀ z, c.Represents W i z x → c.Represents D i (s * z) y := by
    obtain ⟨t,ht⟩ := c.representative W i x
    obtain ⟨p,hp⟩ := (c.range_iff hD _).mpr (h.fits (ht.fits hW))
    refine ⟨(branchπ E F D i).app U.val p,?_⟩
    intro z hz
    obtain ⟨q,hq⟩ := (c.range_iff hD _).mpr (h.fits (hz.fits hW))
    refine ⟨q,hq,?_⟩
    apply (c.branch_eq_iff hD i q p).mpr
    intro hi
    rw [hq,hp,← mul_sub]
    exact h.step hi ((hz.eq_iff ht hW).mp rfl hi)
  choose m hm using act
  refine ⟨{ toFun := m
            map_add' := ?_
            map_smul' := ?_ },fun z x hx => hm x z hx⟩
  · intro x y
    obtain ⟨z,hz⟩ := c.representative W i x
    obtain ⟨t,ht⟩ := c.representative W i y
    have e := hm _ _ (hz.add ht)
    rw [mul_add] at e
    exact e.unique ((hm _ _ hz).add (hm _ _ ht))
  · intro b x
    obtain ⟨z,hz⟩ := c.representative W i x
    have e := hm _ _ (hz.smul b)
    rw [mul_left_comm s] at e
    exact e.unique ((hm _ _ hz).smul b)

end AffineFrame
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AffineFrame.scaling
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.Represents.restrict
