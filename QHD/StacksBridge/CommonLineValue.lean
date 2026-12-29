import QHD.StacksBridge.RestrictLineFrame

/-! # Comparing two generic line coordinates at one nonzero value

Multipliers in the intersection ring clear denominators. In particular
the test does not require the existence of a nowhere vanishing section
on either affine, or of any nonzero global section.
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

private theorem balance (D : AffineRingData E atlas U) {x : H} (hx : x ≠ 0) (y : H) :
    ∃ r s : Γ(X,U.val), D.j s ≠ 0 ∧ D.j r * x = D.j s * y := by
  letI : IsDomain Γ(X,U.val) := D.normal.domain
  letI : Algebra Γ(X,U.val) H := D.j.toAlgebra
  letI : IsFractionRing Γ(X,U.val) H := D.normal.fraction
  obtain ⟨r,s,hs,e⟩ := IsFractionRing.div_surjective Γ(X,U.val) (y / x)
  have hn : D.j s ≠ 0 := by
    intro h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hs) (D.normal.injective (h.trans (map_zero _).symm))
  change D.j r / D.j s = y / x at e
  refine ⟨r,s,hn,?_⟩
  rw [(div_eq_iff hn).mp e,mul_comm (y / x),mul_assoc,div_mul_cancel₀ _ hx]

namespace AffineFrame

theorem nonzero_value (c : AffineFrame ρ f D L (Rows.line P)) :
    ∃ x, c.matrix.eval x ≠ 0 := by
  by_contra! h
  have hz (t : Fin c.matrix.size) : c.matrix.vec t = 0 := (c.matrix.eval_col t).symm.trans (h _)
  have e := c.matrix.expand 1
  simp only [hz,smul_zero,Finset.sum_const_zero] at e
  exact zero_ne_one e

theorem compatible_line_of_one {h : W.val ≤ U.val} (c : AffineFrame ρ f D L (Rows.line P))
    (b : AffineFrame ρ f D' L (Rows.line P))
    (ring : ∀ s, D'.j (X.presheaf.map (homOfLE h).op s) = D.j s)
    (x : Γ(L,U.val)) (hx : c.matrix.eval x ≠ 0)
    (eq : b.matrix.eval (res L h x) = c.matrix.eval x) : Compatible h c b := by
  have mul (t : Γ(X,U.val)) (z : Γ(L,U.val)) :
      b.matrix.eval (res L h (t • z)) = D.j t * b.matrix.eval (res L h z) := by
    unfold res
    rw [Scheme.Modules.map_smul,b.matrix.eval_smul,ring,smul_eq_mul]
  refine ⟨ring,?_⟩
  intro i
  obtain ⟨r,s,hs,e⟩ := balance D hx (c.matrix.vec i)
  have rel : r • x = s • c.matrix.col i := by
    apply c.matrix.injective D.normal.injective
    rw [c.matrix.eval_smul,c.matrix.eval_smul,c.matrix.eval_col,smul_eq_mul,smul_eq_mul,e]
  apply mul_left_cancel₀ hs
  rw [← mul,← rel,mul,eq,e]

end AffineFrame

variable {V : X.affineOpens} {F : AffineRingData E atlas V}
    {h : W.val ≤ U.val} {k : W.val ≤ V.val}
    {c : AffineFrame ρ f D L (Rows.line P)} {d : AffineFrame ρ f F L (Rows.line P)}
    {b : AffineFrame ρ f D' L (Rows.line P)}

def CommonLineValue (D' : AffineRingData E atlas W) (h : W.val ≤ U.val) (k : W.val ≤ V.val)
    (c : AffineFrame ρ f D L (Rows.line P)) (d : AffineFrame ρ f F L (Rows.line P)) : Prop :=
  ∃ (x : Γ(L,U.val)) (y : Γ(L,V.val)) (r s : Γ(X,W.val)),
    r • res L h x = s • res L k y ∧
    D'.j r * c.matrix.eval x = D'.j s * d.matrix.eval y ∧ D'.j s * d.matrix.eval y ≠ 0

namespace CommonLineValue

theorem symm (e : CommonLineValue D' h k c d) : CommonLineValue D' k h d c := by
  obtain ⟨x,y,r,s,rel,eq,ne⟩ := e
  exact ⟨y,x,s,r,rel.symm,eq.symm,fun he => ne (eq.symm.trans he)⟩

theorem of_compatible (l : Compatible h c b) (t : Compatible k d b) :
    CommonLineValue D' h k c d := by
  obtain ⟨x,hx⟩ := c.nonzero_value
  obtain ⟨y,hy⟩ := d.nonzero_value
  obtain ⟨r,s,hs,e⟩ := balance D' hx (d.matrix.eval y)
  refine ⟨x,y,r,s,?_,e,mul_ne_zero hs hy⟩
  apply b.matrix.injective D'.normal.injective
  rw [b.matrix.eval_smul,b.matrix.eval_smul,l.all_sections,t.all_sections,
    smul_eq_mul,smul_eq_mul,e]

theorem transfer (e : CommonLineValue D' h k c d) (l : Compatible h c b)
    (ring : ∀ s, D'.j (X.presheaf.map (homOfLE k).op s) = F.j s) : Compatible k d b := by
  obtain ⟨x,y,r,s,rel,eq,ne⟩ := e
  have hs : D'.j s ≠ 0 := fun z => ne (by rw [z,zero_mul])
  have hy : d.matrix.eval y ≠ 0 := fun z => ne (by rw [z,mul_zero])
  apply d.compatible_line_of_one b ring y hy
  apply mul_left_cancel₀ hs
  have he := congrArg b.matrix.eval rel
  rw [b.matrix.eval_smul,b.matrix.eval_smul,l.all_sections,smul_eq_mul,smul_eq_mul] at he
  exact he.symm.trans eq

theorem glue [L.IsQuasicoherent] (e : CommonLineValue D' h k c d)
    (left : ∀ s, D'.j (X.presheaf.map (homOfLE h).op s) = D.j s)
    (right : ∀ s, D'.j (X.presheaf.map (homOfLE k).op s) = F.j s)
    (other : D'.places.other ⊆ D.places.other ∨ D'.places.other ⊆ F.places.other) :
    ∃ b : AffineFrame ρ f D' L (Rows.line P), Compatible h c b ∧ Compatible k d b := by
  rcases other with l|r
  · obtain ⟨a,ha⟩ := c.restrict_line (D' := D') h left l
    exact ⟨a,ha,e.transfer ha right⟩
  · obtain ⟨a,ha⟩ := d.restrict_line (D' := D') k right r
    exact ⟨a,e.symm.transfer ha left,ha⟩

end CommonLineValue
end QHD.StacksBridge.OpenCech
