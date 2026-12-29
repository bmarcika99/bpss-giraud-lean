import QHD.Log.ComponentWriters

/-! # Constructing the two component symbols for every cut -/

noncomputable section

namespace QHD.Log.AffineFlags
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {W D : ICycle ι} {J : Type} {i : ι}
    {A : Atlas P a} {U : AffineFlags A W J}

namespace BranchFrame
variable (G : U.BranchFrame i) (T : U.TopLayer D i)

def low : T.V →ₗ[K] (J → H) where
  toFun v j := (A.branch i).chart.scalar 0 (G.pair j).det * T.high v j
  map_add' v w := by
    funext j
    simp only [map_add,Pi.add_apply,mul_add]
  map_smul' c v := by
    funext j
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,Algebra.smul_def]
    ring

namespace Readout
variable {G} (r : G.Readout)

theorem scalar_rule (h : 0 ≤ D) (x : U.L.space) (hx : x ∈ U.L.cut D) (v : T.V) :
    T.base.read (r.line x) = v ↔ ∀ j, U.meets j i →
      (A.branch i).chart.vanishes
        ((A.branch i).chart.scalar (W i + D i) (U.l x j) - G.low T v j) := by
  rw [T.eq_iff h _ (r.line_cut h hx)]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [r.line_eq]
  exact (G.adapted j hj).low_iff (G.regular j i hj)
    ((U.orderL D h _).mp hx j i hj) (T.regular h v j hj)

theorem left_rule (h : 0 ≤ D) (x : U.S.space) (hx : x ∈ U.S.cut D) (v : T.V) :
    T.base.read (r.left x) = v ↔ ∀ j, U.meets j i →
      (A.branch i).chart.vanishes
        ((A.branch i).chart.left (W i + D i) (U.s x j) - G.low T v j) := by
  rw [T.eq_iff h _ (r.left_cut h hx)]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [r.left_eq]
  exact (G.adapted j hj).first_iff (G.regular j i hj)
    ((U.orderS D h _).mp hx j i hj) (T.regular h v j hj)

theorem right_rule (h : 0 ≤ D) (x : U.S.space) (hx : x ∈ U.S.cut D)
    (hz : T.base.read (r.left x) = 0) (v : T.V) :
    T.base.read (r.right x) = v ↔ ∀ j, U.meets j i →
      (A.branch i).chart.vanishes
        ((A.branch i).chart.right (W i + D i) (U.s x j) - T.high v j) := by
  rw [T.eq_iff h _ (r.right_cut h hx)]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have hl := (r.left_rule T h x hx 0).mp hz j hj
  rw [map_zero,Pi.zero_apply,sub_zero] at hl
  rw [r.right_eq]
  exact Chart.vanishes_change ((G.adapted j hj).second_diff (G.regular j i hj)
    ((U.orderS D h _).mp hx j i hj) hl)

end Readout

theorem coordinates (G : U.BranchFrame i) (F : U.Complete) (h : 0 ≤ D) : Nonempty (U.Coordinates D i) := by
  obtain ⟨T⟩ := U.topLayer_exists D i
  obtain ⟨r⟩ := G.readout
  exact ⟨{
    V := T.V
    l := T.base.read.comp r.line
    s := (T.base.read.comp r.left).prod (T.base.read.comp r.right)
    o := T.base.read
    ontoL := r.line_onto T F h
    ontoS := r.field_onto T F h
    ontoO := T.base.onto
    low := G.low T
    high := T.high
    scalar := r.scalar_rule T h
    left := r.left_rule T h
    right := r.right_rule T h
    top := T.eq_iff h
  }⟩

end BranchFrame
end QHD.Log.AffineFlags

#print axioms QHD.Log.AffineFlags.BranchFrame.Readout.right_rule
#print axioms QHD.Log.AffineFlags.BranchFrame.coordinates
