import QHD.StacksBridge.GiraudTangentCharts
import QHD.StacksBridge.AxisOverlap

/-! # The tangent symbol on the common affine

Compare the two restricted derivations by their values on the base.
Reduce the derivative of zw - 1 modulo the branch equation. This uses
the actual equation units from the BPSS pair of charts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.TangentLift

open QHD.Numerical QHD.Log OpenCech LaurentPolynomial

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H]
    {P : Plane K H} {a : RCycle ι} {atlas : Atlas P a}
    {F : RationalPair (algebraMap K A) f E O S L atlas}
    [Algebra K Γ(X,F.opens.U)] [Algebra K Γ(X,F.opens.V)]
    {U : AxisPatch F.left} {V : AxisPatch F.right}

/-- Change of the whole multiplier, as an identity of regular functions. -/
theorem change_product (b : RationalPair.AxisOverlap F M U V) (B : ICycle ι) :
    X.presheaf.map (homOfLE F.opens.r).op (equationProduct V.x B) =
      equationProduct b.ratio B * X.presheaf.map (homOfLE F.opens.l).op (equationProduct U.x B) := by
  apply F.overlap.ringData.normal.injective
  rw [map_mul,F.right_res.fields.ring_res,F.left_res.fields.ring_res]
  have e : F.overlap.ringData.j (equationProduct b.ratio B) =
      equationProduct b.multiplier B := by
    simp only [equationProduct,map_prod,map_pow,RationalPair.AxisOverlap.multiplier]
  rw [e]
  exact b.weight_change B

theorem ratio_degree (b : RationalPair.AxisOverlap F M U V) {B : ICycle ι}
    (hB : 0 ≤ B) (i : ι) :
    ∃ c : K, c ≠ 0 ∧ b.proj i (equationProduct b.ratio B) = C c * T (-M.irow B i) := by
  let Q := b.toAxisTransition.quotient i
  choose c hc he using b.degree i
  have hr (k : ι) : Q.Represents (b.multiplier k) (C (c k) * T (-M.entry i k)) :=
    ⟨b.ratio k,rfl,he k⟩
  have nz : equationProduct c B ≠ 0 := by
    unfold equationProduct
    exact Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k)
  refine ⟨equationProduct c B,nz,?_⟩
  obtain ⟨t,ht,eq⟩ := Q.product M i b.multiplier c hr hB
  have e : t = equationProduct b.ratio B := by
    apply F.overlap.ringData.normal.injective
    rw [ht]
    simp only [equationProduct,map_prod,map_pow,RationalPair.AxisOverlap.multiplier]
  subst t
  exact eq

theorem overlap [IsIntegral X] [(structureModule X).IsCoherent] [Nonempty F.opens.over]
    [(resolutionOver (algebraMap K A) f).relativeDifferentials.IsQuasicoherent]
    (b : RationalPair.AxisOverlap F M U V)
    (bl : OverBase (algebraMap K A) f F.opens.U) (br : OverBase (algebraMap K A) f F.opens.V)
    (frac : Fractions (pull f F.opens.over))
    (D : Derivation K A A) (B : ICycle ι) (hB : 0 ≤ B)
    (d : Derivation K Γ(X,F.opens.U) Γ(X,F.opens.U))
    (e : Derivation K Γ(X,F.opens.V) Γ(X,F.opens.V))
    (hd : Scaled (pull f F.opens.U) D U.x B d)
    (he : Scaled (pull f F.opens.V) D V.x B e) (i : ι) :
    AtInfinity (M.irow B i + 2) ((U.axis i).proj (d (U.axis i).z)) ∧
      ((U.axis i).proj (d (U.axis i).z) = 0 →
        (V.axis i).proj (e (V.axis i).z) = 0) := by
  letI := sectionAlgebra (algebraMap K A) f F.opens.over
  let l := (X.presheaf.map (homOfLE F.opens.l).op).hom
  let r := (X.presheaf.map (homOfLE F.opens.r).op).hom
  let q := b.proj i
  let u := equationProduct b.ratio B
  obtain ⟨s,hs⟩ := (Tangent.action_bijective (algebraMap K A) f bl F.opens.affineU).2 d
  obtain ⟨t,ht⟩ := (Tangent.action_bijective (algebraMap K A) f br F.opens.affineV).2 e
  let δ := act K f F.opens.over (res (tangent K f) F.opens.l s)
  let ε := act K f F.opens.over (res (tangent K f) F.opens.r t)
  have left (z) : δ (l z) = l (d z) := by
    rw [← hs]
    exact (Tangent.action_restricts (algebraMap K A) f F.opens.l bl
      (sectionAlgebra_overBase (algebraMap K A) f F.opens.over) s z).symm
  have right (z) : ε (r z) = r (e z) := by
    rw [← ht]
    exact (Tangent.action_restricts (algebraMap K A) f F.opens.r br
      (sectionAlgebra_overBase (algebraMap K A) f F.opens.over) t z).symm
  have pl (a : A) : l (pull f F.opens.U a) = pull f F.opens.over a := pull_res f F.opens.l a
  have pr (a : A) : r (pull f F.opens.V a) = pull f F.opens.over a := pull_res f F.opens.r a
  have mul : r (equationProduct V.x B) = u * l (equationProduct U.x B) := change_product b B
  have agree : ε = u • δ := by
    apply TangentLift.unique frac
    intro a
    change ε (pull f F.opens.over a) = u * δ (pull f F.opens.over a)
    have el := left (pull f F.opens.U a)
    have er := right (pull f F.opens.V a)
    rw [pl,hd.2,map_mul,pl] at el
    rw [pr,he.2,map_mul,pr,mul,mul_assoc] at er
    rw [er,el]
  have along (z) : ε (l z) = u * l (d z) := by
    rw [agree]
    exact congrArg (u * ·) (left z)
  let G : ComponentEquation E i ⟨F.opens.V,F.opens.affineV⟩ := ⟨V.x i,V.equation i⟩
  have ker (y) : q y = 0 ↔ r (V.x i) ∣ y :=
    (b.kernel i y).trans ((G.restrictTo (V := ⟨F.opens.over,F.affineOver⟩) F.opens.r).ideal y)
  have stable (y) (hy : q y = 0) : q (ε y) = 0 := by
    obtain ⟨z,hz⟩ := (ker y).mp hy
    obtain ⟨v,hv⟩ := he.1 i
    apply (ker _).mpr
    refine ⟨ε z + z * r v,?_⟩
    rw [hz,ε.leibniz,smul_eq_mul,smul_eq_mul,right,hv,map_mul]
    ring
  have ql (z) : q (l z) = ((U.axis i).proj z).toLaurent := b.left i z
  have qr (z) : q (r z) = invert ((V.axis i).proj z).toLaurent := b.right i z
  have hz : q (l (U.axis i).z) = T 1 := by rw [ql,(U.axis i).coord,Polynomial.toLaurent_X]
  have hw : q (r (V.axis i).z) = T (-1) := by
    rw [qr,(V.axis i).coord,Polynomial.toLaurent_X,invert_T]
  obtain ⟨c,hc,hu⟩ := ratio_degree b hB i
  change q u = C c * T (-M.irow B i) at hu
  have h := stable (l (U.axis i).z * r (V.axis i).z - 1) (by
    rw [map_sub,map_one,map_mul,hz,hw,← T_add,add_neg_cancel,T_zero,sub_self])
  rw [map_sub,ε.map_one_eq_zero,sub_zero,ε.leibniz,smul_eq_mul,smul_eq_mul,right,along,
    map_add q,map_mul q,map_mul q,map_mul q,hz,hw,hu,ql,qr] at h
  letI : CharZero K := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ K).injective
    simpa using h⟩
  exact tangent_transition hc h

end QHD.StacksBridge.TangentLift
