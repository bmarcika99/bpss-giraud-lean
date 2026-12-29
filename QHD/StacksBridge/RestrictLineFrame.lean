import QHD.StacksBridge.RationalPair
import QHD.StacksBridge.AffineArrowDescent
import QHD.StacksBridge.CartierComponents

/-! # Restricting a line frame to a smaller affine

Extend the dual coefficients to subopens by quasi-coherence. The
reconstruction endomorphism is the identity on the whole slice since
it is the identity on the original affine. The two integral row tests
are inherited from the original list of divisorial places.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {E : ι → X.IdealSheafData} {L : X.Modules} {U W : X.affineOpens}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H]
    {P : Plane K H} {a : RCycle ι} {atlas : Atlas P a}
    {D : AffineRingData E atlas U} {D' : AffineRingData E atlas W}

namespace OpenAction

variable {V : X.Opens} {n : ℕ}

private def coefficient (a : OpenAction L (structureModule X) V) {Z : X.Opens}
    (h : Z ≤ V) : Γ(L,Z) →ₗ[Γ(X,Z)] Γ(X,Z) where
  toFun := a.app Z h
  map_add' := map_add _
  map_smul' := fun r x => a.linear Z h r x

private theorem coefficient_res (a : OpenAction L (structureModule X) V)
    {Z Z' : X.Opens} (h : Z ≤ V) (k : Z' ≤ Z) (x : Γ(L,Z)) :
    a.coefficient (k.trans h) (res L k x) = X.presheaf.map (homOfLE k).op (a.coefficient h x) :=
  a.natural h k x

private def projector (c : Fin n → Γ(L,V))
    (l : Fin n → OpenAction L (structureModule X) V) : OpenAction L L V where
  app Z h := AddCommGrpCat.ofHom <| AddMonoidHom.mk'
    (fun x : Γ(L,Z) => ∑ i, (l i).coefficient h x • res L h (c i))
    (by
      intro x y
      change (∑ i, (l i).coefficient h (x + y) • res L h (c i)) =
        (∑ i, (l i).coefficient h x • res L h (c i)) +
          ∑ i, (l i).coefficient h y • res L h (c i)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e := ((l i).coefficient h).map_add x y
      exact (congrArg (fun r : Γ(X,Z) => (r • res L h (c i) : Γ(L,Z))) e).trans
        (add_smul ((l i).coefficient h x) ((l i).coefficient h y) (res L h (c i))))
  linear Z h r x := by
    change (∑ i, (l i).coefficient h (r • x) • res L h (c i)) =
      r • ∑ i, (l i).coefficient h x • res L h (c i)
    simp only [map_smul,smul_eq_mul,mul_smul,Finset.smul_sum]
  natural h k x := by
    change (∑ i, (l i).coefficient (k.trans h) (res L k x) • res L (k.trans h) (c i)) =
      res L k (∑ i, (l i).coefficient h x • res L h (c i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coefficient_res,← res_res L k h]
    unfold res
    rw [Scheme.Modules.map_smul]

theorem restrict_splitting [L.IsQuasicoherent] (h : W.val ≤ U.val)
    (col : Fin n → Γ(L,U.val)) (coeff : Fin n → (Γ(L,U.val) →ₗ[Γ(X,U.val)] Γ(X,U.val)))
    (split : ∀ x, (∑ i, coeff i x • col i) = x) :
    ∃ b : Fin n → (Γ(L,W.val) →ₗ[Γ(X,W.val)] Γ(X,W.val)),
      (∀ y, (∑ i, b i y • res L h (col i)) = y) ∧
      ∀ i x, b i (res L h x) = X.presheaf.map (homOfLE h).op (coeff i x) := by
  choose l hl using fun i =>
    OpenAction.extend (F := L) (G := structureModule X) U.property (coeff i)
  have he (i : Fin n) (x : Γ(L,U.val)) : (l i).coefficient le_rfl x = coeff i x := hl i x
  have self (x : Γ(L,U.val)) : res L le_rfl x = x := by
    change L.presheaf.map (𝟙 (op U.val)) x = x
    exact congrArg (fun m : Γ(L,U.val) ⟶ Γ(L,U.val) => m x)
      (L.presheaf.map_id (op U.val))
  let A := projector col l
  let I := OpenAction.ofHom (𝟙 L) U.val
  have e (x : Γ(L,U.val)) : A.app U.val le_rfl x = I.app U.val le_rfl x := by
    change (∑ i, (l i).coefficient le_rfl x • res L le_rfl (col i)) = x
    simp only [he,self,split]
  refine ⟨fun i => (l i).coefficient h,?_,?_⟩
  · intro y
    exact congrArg (fun m : Γ(L,W.val) ⟶ Γ(L,W.val) => m y)
      (A.determined I U.property e W.val h)
  · intro i x
    exact ((l i).coefficient_res le_rfl h x).trans
      (congrArg (fun z => X.presheaf.map (homOfLE h).op z) (he i x))

end OpenAction

namespace AffineFrame

theorem restrict_line [L.IsQuasicoherent] (h : W.val ≤ U.val)
    (c : AffineFrame ρ f D L (Rows.line P))
    (ring : ∀ s, D'.j (X.presheaf.map (homOfLE h).op s) = D.j s)
    (other : D'.places.other ⊆ D.places.other) :
    ∃ b : AffineFrame ρ f D' L (Rows.line P), Compatible h c b := by
  obtain ⟨a,ha,ea⟩ := OpenAction.restrict_splitting (U := U) (W := W) (L := L)
    h c.matrix.col c.matrix.coeff c.matrix.reconstruct
  have old (p : D'.places.Point) : ∃ q : D.places.Point, D'.places.chart p = D.places.chart q := by
    rcases p with i|C
    · exact ⟨.inl ⟨i.val,meets_of_le (B := D) (B' := D') h i.val i.property⟩,rfl⟩
    · exact ⟨.inr ⟨C.val,other C.property⟩,rfl⟩
  let m : D'.places.FrameMatrix D'.j Γ(L,W.val) (Rows.line P) := {
    size := c.matrix.size
    col := fun i => res L h (c.matrix.col i)
    coeff := a
    reconstruct := ha
    vec := c.matrix.vec
    row := c.matrix.row
    expand := c.matrix.expand
    agree := by intro i j; rw [ea,ring,c.matrix.agree]
    forward := by
      intro p b i
      obtain ⟨q,hq⟩ := old p
      rw [hq]
      exact c.matrix.forward q b i
    backward := by
      intro p i
      obtain ⟨q,hq⟩ := old p
      rw [hq]
      exact c.matrix.backward q i }
  have sc (k : K) (y : H) :
      D'.j (scalars X W.val (baseRingHom A f (ρ k))) • y = k • y := by
    have e (s : Γ(X,⊤)) :
        X.presheaf.map (homOfLE h).op (scalars X U.val s) = scalars X W.val s := by
      change X.presheaf.map (homOfLE h).op
        (X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op s) = _
      rw [← CommRingCat.comp_apply,← Functor.map_comp] <;> rfl
    rw [← e,ring,c.constants]
  exact ⟨⟨m,sc⟩,ring,fun i => m.eval_col i⟩

end AffineFrame
end QHD.StacksBridge.OpenCech
