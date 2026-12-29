import QHD.Geometry.CanonicalLayer
import QHD.Log.ComponentSymbols

/-! # Reading the common coefficient space from the top forms

The high representative of a class is the top coefficient of any fixed
linear lift. The equivalence below uses only the actual order tests. -/

noncomputable section

namespace QHD.Log.AffineFlags
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {W D : ICycle ι} {J : Type} {i : ι}
    {A : Atlas P a} {U : AffineFlags A W J}

structure TopLayer (U : AffineFlags A W J) (D : ICycle ι) (i : ι) where
  V : ModuleCat.{u} K
  base : U.O.Layer D i V
  lift : V →ₗ[K] U.O.space
  mem : ∀ v, lift v ∈ U.O.cut D
  back : ∀ v, base.read (lift v) = v

theorem topLayer_exists (U : AffineFlags A W J) (D : ICycle ι) (i : ι) :
    Nonempty (U.TopLayer D i) := by
  obtain ⟨V,⟨B⟩⟩ := U.O.layer_exists D i
  obtain ⟨g,hg,e⟩ := B.lifts
  exact ⟨⟨V,B,g,hg,e⟩⟩

private theorem next_top (hD : 0 ≤ D) (x : U.O.space) (hx : x ∈ U.O.cut D) :
    x ∈ U.O.cut (bump D i) ↔ ∀ j, U.meets j i →
      (A.branch i).chart.vanishes ((A.branch i).chart.top (W i + D i) (U.o x j)) := by
  rw [U.orderO _ (hD.trans (le_bump D i))]
  constructor
  · intro h j hj
    apply (Chart.top_step _ _ _).mp
    simpa only [Transverse.chart, bump_same, add_assoc] using h j i hj
  · intro h j t ht
    by_cases e : t = i
    · subst t
      simpa only [Transverse.chart, bump_same, add_assoc] using
        ((A.branch i).chart.top_step (W i + D i) (U.o x j)).mpr (h j ht)
    · rw [bump_other _ e]
      exact (U.orderO D hD x).mp hx j t ht

namespace TopLayer

variable (T : U.TopLayer D i)

def high : T.V →ₗ[K] (J → H) where
  toFun v j := (A.branch i).chart.top (W i + D i) (U.o (T.lift v) j)
  map_add' v w := by
    funext j
    simp only [map_add,Pi.add_apply,Chart.top,mul_add]
  map_smul' c v := by
    funext j
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,Algebra.smul_def,Chart.top]
    ring

theorem regular (hD : 0 ≤ D) (v : T.V) (j : J) (hj : U.meets j i) :
    T.high v j ∈ (A.branch i).R :=
  (U.orderO D hD _).mp (T.mem v) j i hj

theorem eq_iff (hD : 0 ≤ D) (x : U.O.space) (hx : x ∈ U.O.cut D) (v : T.V) :
    T.base.read x = v ↔ ∀ j, U.meets j i →
      (A.branch i).chart.vanishes
        ((A.branch i).chart.top (W i + D i) (U.o x j) - T.high v j) := by
  have hm := (U.O.cut D).sub_mem hx (T.mem v)
  have he := (T.base.detect _ hm).symm.trans (next_top (U := U) (i := i) hD _ hm)
  rw [map_sub,T.back,sub_eq_zero] at he
  simp only [map_sub,Pi.sub_apply,Chart.top,mul_sub] at he
  exact he

theorem lift_test (hD : 0 ≤ D) (v : T.V) (j : J) (hj : U.meets j i) :
    (A.branch i).chart.vanishes
      ((A.branch i).chart.top (W i + D i) (U.o (T.lift v) j) - T.high v j) :=
  (T.eq_iff hD _ (T.mem v) v).mp (T.back v) j hj

end TopLayer
end QHD.Log.AffineFlags

#print axioms QHD.Log.AffineFlags.topLayer_exists
#print axioms QHD.Log.AffineFlags.TopLayer.eq_iff
