import QHD.StacksBridge.BranchScaling

/-! # Multiplication on the affine part of a component

We descend both factors to the component. A cyclic generator of the first
factor acts bijectively on the second. The argument uses the dual family
of a Cartier ideal in the ambient affine ring, even when the ideal itself
has no global generator there. -/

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

namespace AffineFrame

variable (o : AffineFrame ρ f B O (Rows.volume P)) (c : AffineFrame ρ f B F r)
    [O.IsCoherent] [F.IsCoherent]

private theorem can_raise (B : AffineRingData E atlas U) (W : ICycle ι) (j : ι) {s : H}
    (hs : B.places.fits (Rows.volume P) (basisCycle j) s) :
    B.Allows W (bump W j) s := by
  intro p
  have he := hs p true
  rw [Places.volume_apply] at he
  refine ⟨_,he,?_⟩
  rw [Places.factor_step]
  ring

private theorem can_lower (B : AffineRingData E atlas U) (W : ICycle ι) (j : ι)
    (k : Fin (B.cartier j).size) :
    B.Allows (bump W j) W ((B.cartier j).dual k) := by
  intro p
  refine ⟨_,(B.cartier j).poles k p,?_⟩
  rw [Places.factor_step,mul_mul_mul_comm,inv_mul_cancel₀ (B.places.factor_ne _ _),one_mul,
    mul_comm]

private theorem change_first {s t z : H}
    {y : Γ(onComponent E O (basisCycle j) i,U.val)}
    {x : Γ(onComponent E F W i,U.val)}
    {v : Γ(onComponent E F (bump W j) i,U.val)}
    (hW : 0 ≤ W) (hs : o.Represents (basisCycle j) i s y)
    (ht : o.Represents (basisCycle j) i t y) (hz : c.Represents W i z x)
    (hv : c.Represents (bump W j) i (s * z) v) :
    c.Represents (bump W j) i (t * z) v := by
  have hb := hW.trans (le_bump W j)
  obtain ⟨q,hq⟩ := (c.range_iff hb _).mpr
    ((can_raise B W j (ht.fits (basis_nonneg j))).fits (hz.fits hW))
  have hq' : c.Represents (bump W j) i (t * z) ((branchπ E F (bump W j) i).app U.val q) :=
    ⟨q,hq,rfl⟩
  refine ⟨q,hq,(hq'.eq_iff hv hb).mpr ?_⟩
  intro hi b
  let p : B.places.Point := .inl ⟨i,hi⟩
  let C := (atlas.branch i).chart
  have he := (ht.eq_iff hs (basis_nonneg j)).mp rfl hi true
  have hv₀ : Rows.volume P C true (t - s) = t - s := Places.volume_apply B.places p true _
  rw [hv₀] at he
  have hx : (C.x ^ W i)⁻¹ * r C b z ∈ C.R := hz.fits hW p b
  have sm : r C b ((t - s) * z) = (t - s) * r C b z := map_smul (r C b) (t - s) z
  change (C.x ^ (bump W j i + 1))⁻¹ * r C b (t * z - s * z) ∈ C.R
  have e : bump W j i + 1 = (basisCycle j i + 1) + W i := by
    rw [bump_eq_add_basis,Pi.add_apply]
    omega
  rw [← sub_mul,sm,e,zpow_add₀ C.hx,mul_inv_rev]
  have hh : (C.x ^ W i)⁻¹ * (C.x ^ (basisCycle j i + 1))⁻¹ * ((t - s) * r C b z) =
      (C.x ^ (basisCycle j i + 1))⁻¹ * (t - s) * ((C.x ^ W i)⁻¹ * r C b z) := by ring
  rw [hh]
  exact C.R.mul_mem he hx

/-- Only the map in the second variable needs to be bundled. -/
structure BranchProduct (W : ICycle ι) (i j : ι) where
  mul : Γ(onComponent E O (basisCycle j) i,U.val) →
    Γ(onComponent E F W i,U.val) →ₗ[Γ(X,U.val)] Γ(onComponent E F (bump W j) i,U.val)
  spec : ∀ s y z x, o.Represents (basisCycle j) i s y → c.Represents W i z x →
    c.Represents (bump W j) i (s * z) (mul y x)

theorem product_exists (hW : 0 ≤ W) (i j : ι) : Nonempty (BranchProduct o c W i j) := by
  have maps (y : Γ(onComponent E O (basisCycle j) i,U.val)) :
      ∃ m : Γ(onComponent E F W i,U.val) →ₗ[Γ(X,U.val)] Γ(onComponent E F (bump W j) i,U.val),
        ∀ s z x, o.Represents (basisCycle j) i s y → c.Represents W i z x →
          c.Represents (bump W j) i (s * z) (m x) := by
    obtain ⟨t,ht⟩ := o.representative (basisCycle j) i y
    obtain ⟨m,hm⟩ := c.scaling hW (hW.trans (le_bump W j)) i
      (can_raise B W j (ht.fits (basis_nonneg j)))
    exact ⟨m,fun _ _ _ hs hz => change_first o c hW ht hs hz (hm _ _ hz)⟩
  choose m hm using maps
  exact ⟨⟨m,fun s y z x => hm y s z x⟩⟩

namespace BranchProduct

variable {o c} (m : BranchProduct o c W i j)

theorem smul_left (b : Γ(X,U.val)) (y : Γ(onComponent E O (basisCycle j) i,U.val))
    (x : Γ(onComponent E F W i,U.val)) : m.mul (b • y) x = b • m.mul y x := by
  obtain ⟨s,hs⟩ := o.representative _ i y
  obtain ⟨t,ht⟩ := c.representative _ i x
  have e := m.spec _ _ _ _ (hs.smul b) ht
  rw [mul_assoc] at e
  exact e.unique ((m.spec _ _ _ _ hs ht).smul b)

theorem natural {o' : AffineFrame ρ f B' O (Rows.volume P)} {c' : AffineFrame ρ f B' F r}
    (m' : BranchProduct o' c' W i j) {l : U'.val ≤ U.val} (ho : Compatible l o o')
    (hc : Compatible l c c') (y : Γ(onComponent E O (basisCycle j) i,U.val))
    (x : Γ(onComponent E F W i,U.val)) :
    res (onComponent E F (bump W j) i) l (m.mul y x) =
      m'.mul (res (onComponent E O (basisCycle j) i) l y) (res (onComponent E F W i) l x) := by
  obtain ⟨s,hs⟩ := o.representative _ i y
  obtain ⟨t,ht⟩ := c.representative _ i x
  exact ((m.spec _ _ _ _ hs ht).restrict hc).unique
    (m'.spec _ _ _ _ (hs.restrict ho) (ht.restrict hc))

/-- Cartier duality supplies both a left and a right inverse after
restriction. The lift of a branch generator need not generate the ideal. -/
theorem bijective (hW : 0 ≤ W) (y : Γ(onComponent E O (basisCycle j) i,U.val))
    (hy : ∀ a : Γ(onComponent E O (basisCycle j) i,U.val), ∃ b : Γ(X,U.val), a = b • y) :
    Function.Bijective (m.mul y) := by
  let I := B.cartier j
  let g (k : Fin I.size) := B.j (I.gen k)
  have gen (k : Fin I.size) :
      ∃ a : Γ(onComponent E O (basisCycle j) i,U.val), o.Represents (basisCycle j) i (g k) a := by
    have hg : B.places.fits (Rows.volume P) (basisCycle j) (g k) := by
      intro p b
      rw [Places.volume_apply]
      exact I.vanishing _ (I.mem k) p
    obtain ⟨p,hp⟩ := (o.range_iff (basis_nonneg j) _).mpr hg
    exact ⟨_,p,hp,rfl⟩
  choose a ha using gen
  choose b hb using fun k => hy (a k)
  choose d hd using fun k : Fin I.size =>
    c.scaling (hW.trans (le_bump W j)) hW i (can_lower B W j k)
  have sum_eq (s : H) : ∑ k, g k * (I.dual k * s) = s := by
    simp only [← mul_assoc,← Finset.sum_mul]
    exact (congrArg (fun t : H => t * s) I.unit).trans (one_mul s)
  have left (x : Γ(onComponent E F W i,U.val)) :
      ∑ k, d k (m.mul (a k) x) = x := by
    obtain ⟨s,hs⟩ := c.representative W i x
    have e := represents_sum Finset.univ (fun k => g k * (I.dual k * s))
      (fun k => d k (m.mul (a k) x)) (c := c) (W := W) (i := i) (fun k => by
        rw [mul_left_comm]
        exact hd k _ _ (m.spec _ _ _ _ (ha k) hs))
    rw [sum_eq] at e
    exact e.unique hs
  have right (z : Γ(onComponent E F (bump W j) i,U.val)) :
      ∑ k, m.mul (a k) (d k z) = z := by
    obtain ⟨s,hs⟩ := c.representative _ i z
    have e := represents_sum Finset.univ (fun k => g k * (I.dual k * s))
      (fun k => m.mul (a k) (d k z)) (c := c) (W := bump W j) (i := i)
      (fun k => m.spec _ _ _ _ (ha k) (hd k _ _ hs))
    rw [sum_eq] at e
    exact e.unique hs
  constructor
  · intro x x' e
    calc
      x = ∑ k, d k (m.mul (a k) x) := (left x).symm
      _ = ∑ k, d k (m.mul (a k) x') := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hb k,m.smul_left,m.smul_left,e]
      _ = x' := left x'
  · intro z
    refine ⟨∑ k, b k • d k z,?_⟩
    rw [map_sum]
    refine Eq.trans ?_ (right z)
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,hb k,m.smul_left]

end BranchProduct
end AffineFrame
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AffineFrame.product_exists
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.BranchProduct.bijective
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.BranchProduct.natural
