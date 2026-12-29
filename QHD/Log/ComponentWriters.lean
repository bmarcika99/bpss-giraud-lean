import QHD.Log.ComponentReadout

/-! # Representatives of prescribed component coefficients

Write a scalar using the determinant and a field using the pair itself.
The representatives retain every prescribed vanishing order, including
the orders at the other components. -/

noncomputable section

namespace QHD.Log.AffineFlags
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {W D : ICycle ι} {J : Type} {i : ι}
    {A : Atlas P a} {U : AffineFlags A W J}

namespace BranchFrame
variable (G : U.BranchFrame i)

theorem write_line (F : U.Complete) (h : 0 ≤ D) (x : U.O.space) (hx : x ∈ U.O.cut D) :
    ∃ z ∈ U.L.cut D, ∀ j, U.l z j = (G.pair j).det * U.o x j := by
  let b (j : J) := (G.pair j).det * U.o x j
  have near (B : ICycle ι) (hB : 0 ≤ B) (h' : x ∈ U.O.cut B) (j : J) (k : ι)
      (hk : U.meets j k) : (A.branch k).chart.scalar (W k + B k) (b j) ∈ (A.branch k).R := by
    have d := G.regular j k hk
    unfold b
    rw [Chart.scalar_product d.unitTop]
    exact (A.branch k).R.mul_mem d.det_mem ((U.orderO B hB _).mp h' j k hk)
  obtain ⟨z,hz⟩ := F.extendL b (near 0 le_rfl (U.O.start x)) (by
    intro j C hC
    have d := G.away j C hC
    unfold b
    rw [Chart.scalar_product d.unitTop]
    exact C.R.mul_mem d.det_mem (F.awayO x j C hC))
  refine ⟨z,(U.orderL D h _).mpr ?_,fun j => congrFun hz j⟩
  rw [hz]
  exact near D h hx

theorem write_field (F : U.Complete) (h : 0 ≤ D)
    (x y : U.O.space) (hx : x ∈ U.O.cut D) (hy : y ∈ U.O.cut D) :
    ∃ z ∈ U.S.cut D, ∀ j, U.s z j = U.o x j • (G.pair j).t + U.o y j • (G.pair j).n := by
  let b (j : J) := U.o x j • (G.pair j).t + U.o y j • (G.pair j).n
  have near (B : ICycle ι) (hB : 0 ≤ B) (h₁ : x ∈ U.O.cut B) (h₂ : y ∈ U.O.cut B)
      (j : J) (k : ι) (hk : U.meets j k) :
      (A.branch k).chart.regular (W k + B k) (b j) := by
    have d := G.regular j k hk
    exact Chart.combine d.unitTop d.tangent d.normal
      ((U.orderO B hB _).mp h₁ j k hk) ((U.orderO B hB _).mp h₂ j k hk)
  obtain ⟨z,hz⟩ := U.extendS b (near 0 le_rfl (U.O.start x) (U.O.start y)) (by
    intro j C hC
    have d := G.away j C hC
    exact Chart.combine d.unitTop d.tangent d.normal (F.awayO x j C hC) (F.awayO y j C hC))
  refine ⟨z,(U.orderS D h _).mpr ?_,fun j => congrFun hz j⟩
  rw [hz]
  exact near D h hx hy

namespace Readout
variable {G} (r : G.Readout) (T : U.TopLayer D i)

private theorem recover (G : U.BranchFrame i) (h : 0 ≤ D) (v : T.V)
    (x : U.O.space) (hx : x ∈ U.O.cut D)
    (e : ∀ j, U.o x j = (G.pair j).q * (G.pair j).det * U.o (T.lift v) j) :
    T.base.read x = v := by
  apply (T.eq_iff h x hx v).mpr
  intro j hj
  rw [e]
  exact (G.adapted j hj).reconstruct (G.regular j i hj)
    ((U.orderO D h _).mp (T.mem v) j i hj)

theorem line_onto (F : U.Complete) (h : 0 ≤ D) (v : T.V) :
    ∃ x ∈ U.L.cut D, T.base.read (r.line x) = v := by
  obtain ⟨x,hx,e⟩ := G.write_line F h (T.lift v) (T.mem v)
  refine ⟨x,hx,recover T G h v _ (r.line_cut h hx) ?_⟩
  intro j
  rw [r.line_eq,e,mul_assoc]

theorem field_onto (F : U.Complete) (h : 0 ≤ D) (v : T.V × T.V) :
    ∃ x ∈ U.S.cut D, (T.base.read (r.left x),T.base.read (r.right x)) = v := by
  obtain ⟨x,hx,e⟩ := G.write_field F h (T.lift v.1) (T.lift v.2) (T.mem _) (T.mem _)
  refine ⟨x,hx,Prod.ext ?_ ?_⟩
  · apply recover T G h v.1 _ (r.left_cut h hx)
    intro j
    rw [r.left_eq,e,ComponentPair.first_combine]
  · apply recover T G h v.2 _ (r.right_cut h hx)
    intro j
    rw [r.right_eq,e,ComponentPair.second_combine]

end Readout
end BranchFrame
end QHD.Log.AffineFlags

#print axioms QHD.Log.AffineFlags.BranchFrame.Readout.line_onto
#print axioms QHD.Log.AffineFlags.BranchFrame.Readout.field_onto
