import QHD.StacksBridge.SingularConstants
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! # Local exactness of augmented singular cochains

A homotopy to a constant map gives a primitive up to a cochain pulled
back from a point. In positive degrees the point complex is exact,
even though we are using unnormalized chains.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace Opposite

open QHD.Deformation.RationalHomology
open scoped Simplicial

variable {V W : TopCat.{0}} {L : Type} [Field L] [CharZero L] {i : ℤ}

theorem point_chains_exact (hi : 0 < i) : (chains pointSpace).ExactAt i := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
  apply ((singularQ.obj pointSpace).extend_exactAt_iff ComplexShape.embeddingUpNat.op
    (show ComplexShape.embeddingUpNat.op.f n = (n : ℤ) from rfl)).mpr
  exact AlgebraicTopology.singularChainComplexFunctor_exactAt_of_totallyDisconnectedSpace
    (ModuleCat.{0} ℚ) n (ModuleCat.of ℚ ℚ) pointSpace (by omega)

theorem point_primitive (hi : 0 < i) (a : SCo L pointSpace i) (ha : cob a (i+1) = 0) :
    ∃ b : SCo L pointSpace (i-1), cob b i = a := by
  have hp : (ComplexShape.down ℤ).prev i = i+1 := (ComplexShape.down ℤ).prev_eq' rfl
  have hn : (ComplexShape.down ℤ).next i = i-1 :=
    (ComplexShape.down ℤ).next_eq' (show (i-1 : ℤ) + 1 = i by omega)
  have he := (HomologicalComplex.exactAt_iff' (K := chains pointSpace)
    (i := i+1) (j := i) (k := i-1) hp hn).mp (point_chains_exact hi)
  apply through_range L ((chains pointSpace).d i (i-1)).hom a
  intro z hz
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp he z hz
  change (chains pointSpace).d (i+1) i y = z at hy
  rw [← hy]
  exact LinearMap.congr_fun ha y

theorem homotopy_difference {f g : V ⟶ W} (H : TopCat.Homotopy f g)
    (a : SCo L W i) (ha : cob a (i+1) = 0) :
    ∃ b : SCo L V (i-1), cob b i = pullC f i a - pullC g i a := by
  let T : Homotopy (chainPush f) (chainPush g) :=
    (H.singularChainComplexFunctorObjMap (ModuleCat.of ℚ ℚ)).extend
      ComplexShape.embeddingUpNat.op
  refine ⟨a.comp (T.hom (i-1) i).hom, ?_⟩
  have step : (chainPush f).f i - (chainPush g).f i =
      (chains V).d i (i-1) ≫ T.hom (i-1) i +
        T.hom i (i+1) ≫ (chains W).d (i+1) i := by
    calc
      _ = (Homotopy.nullHomotopicMap T.hom).f i :=
        congrArg (fun m : chains V ⟶ chains W => m.f i) T.sub_eq_nullHomotopicMap
      _ = _ := Homotopy.nullHomotopicMap_f (ComplexShape.down_mk (i+1) i rfl)
        (ComplexShape.down_mk i (i-1) (by omega)) _
  apply LinearMap.ext
  intro z
  have h := congrArg (fun m : (chains V).X i ⟶ (chains W).X i => a (m z)) step
  change a ((chainPush f).f i z - (chainPush g).f i z) =
    a (T.hom (i-1) i ((chains V).d i (i-1) z) +
      (chains W).d (i+1) i (T.hom i (i+1) z)) at h
  have hz : a ((chains W).d (i+1) i (T.hom i (i+1) z)) = 0 :=
    LinearMap.congr_fun ha _
  rw [map_sub, map_add, hz, add_zero] at h
  exact h.symm

abbrev toPoint (V : TopCat.{0}) : V ⟶ pointSpace :=
  TopCat.ofHom (ContinuousMap.const V ())

abbrev fromPoint (y : W) : pointSpace ⟶ W :=
  TopCat.ofHom (ContinuousMap.const pointSpace y)

theorem pullC_locally_constant (f : V ⟶ W) (hf : f.hom.Nullhomotopic)
    (a : SCo L W 0) (ha : cob a 1 = 0) :
    ∃ c : L, constC V c = pullC f 0 a := by
  obtain ⟨y, ⟨h⟩⟩ := hf
  obtain ⟨b, hb⟩ := homotopy_difference (f := f) (g := toPoint V ≫ fromPoint y) h a ha
  have hz : cob b 0 = 0 := by
    rw [negative_cochain (by decide) b] <;> rfl
  have e := sub_eq_zero.mp (hb.symm.trans hz)
  obtain ⟨c, hc⟩ := point_constants (pullC (fromPoint y) 0 a)
  refine ⟨c, ?_⟩
  rw [e, pullC_comp, ← hc, pullC_const]

theorem pullC_primitive (f : V ⟶ W) (hf : f.hom.Nullhomotopic) (hi : 0 < i)
    (a : SCo L W i) (ha : cob a (i+1) = 0) :
    ∃ b : SCo L V (i-1), cob b i = pullC f i a := by
  obtain ⟨y, ⟨h⟩⟩ := hf
  obtain ⟨b, hb⟩ := homotopy_difference (f := f) (g := toPoint V ≫ fromPoint y) h a ha
  have hc : cob (pullC (fromPoint y) i a) (i+1) = 0 := by
    rw [← pullC_cob, ha] <;> rfl
  obtain ⟨c, he⟩ := point_primitive hi _ hc
  refine ⟨b + pullC (toPoint V) (i-1) c, ?_⟩
  change cob b i + cob (pullC (toPoint V) (i-1) c) i = _
  rw [hb, ← pullC_cob, he, pullC_comp, sub_add_cancel]

end QHD.StacksBridge.HodgeComparison
