import QHD.Log.ComponentSymbols
import QHD.GoodCharacteristic.FlagFiltration

/-! # Read normal symbols using the coefficient-field residue -/

noncomputable section

namespace QHD.Log.AffineFlags
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
    {F : Type w} [Field F] [Algebra K F] {P : Plane K F}
    {a : RCycle ι} {W D T : ICycle ι} {J : Type} {i : ι}
    {A : Atlas P a} {U : AffineFlags A W J}

/-- The two symbols are read in the actual rational frames, using only
the invertible power in the atlas. -/
def Coordinates.symbols_over (G : U.Coordinates D i) (h : 0 ≤ D) (d : U.Connection) :
    d.row.Symbols D i (A.weightScalar (W + D) i) where
  V := G.V
  l := ⟨G.l,G.ontoL,G.detectL h⟩
  s := ⟨G.s,G.ontoS,G.detectS h⟩
  o := ⟨G.o,G.ontoO,G.detectO h⟩
  first := by
    change ∀ (x : U.L.space), x ∈ U.L.cut D →
      (G.s (d.d₀.map x)).1 = A.weightScalar (W+D) i • G.l x
    intro x hx
    apply (G.left _ (d.d₀.preserves D h x hx) _).mpr
    intro j hj
    rw [d.first,Chart.first_left,map_smul,Pi.smul_apply]
    have hn := (A.branch i).adapted.normal (W i + D i) ((U.orderL D h _).mp hx j i hj)
    rw [show (A.branch i).chart.toFrame.weight (W i + D i) =
      algebraMap K F (A.weightScalar (W+D) i) from
        A.weight_eq_map_weightScalar (W+D) i] at hn
    exact Chart.vanishes.transport_scalar _ hn ((G.scalar x hx _).mp rfl j hj)
  second := by
    change ∀ (y : U.S.space), y ∈ U.S.cut D → (G.s y).1 = 0 →
      G.o (d.d₁.map y) = A.weightScalar (W+D) i • (G.s y).2
    intro y hy hz
    apply (G.top _ (d.d₁.preserves D h y hy) _).mpr
    intro j hj
    rw [d.second,map_smul,Pi.smul_apply]
    have hl := (G.left y hy 0).mp hz j hj
    rw [map_zero,Pi.zero_apply,sub_zero] at hl
    have hn := (A.branch i).adapted.residue (W i + D i) (U.s y j)
      ((U.orderS D h _).mp hy j i hj) hl
    rw [show (A.branch i).chart.toFrame.weight (W i + D i) =
      algebraMap K F (A.weightScalar (W+D) i) from
        A.weight_eq_map_weightScalar (W+D) i] at hn
    exact Chart.vanishes.transport_scalar _ hn ((G.right y hy hz _).mp rfl j hj)

/-- Construct the bounded filtration on either of the two Cech degrees. -/
theorem Connection.filtered_bounded (d : U.Connection) (hT : 0 ≤ T)
    (r : ι → ℕ → K) (hr : ∀ i n, n < (T i).toNat → r i n ≠ 0)
    (weight : ∀ B i, 0 ≤ B → (B i).toNat < (T i).toNat →
      A.weightScalar (W+B) i = r i (B i).toNat)
    (localData : ∀ B i, 0 ≤ B → Nonempty (U.Coordinates B i)) :
    BoundedNormalFiltration r (fun i n => n < (T i).toNat) (d.row.row hT) := by
  apply d.row.bounded_filtration hT hr
  intro B j hB hn
  obtain ⟨G⟩ := localData B j hB
  rw [← weight B j hB hn]
  exact ⟨G.symbols_over hB d⟩

end QHD.Log.AffineFlags
