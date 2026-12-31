import QHD.StacksBridge.SmallSingularChains
import QHD.StacksBridge.Subdivision.SingularHomology.Subdivision
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-! # Naturality and support of the singular subdivision homotopy

The cochains in the BPSS comparison use the extension by zero of the
rational singular complex. Extend subdivision and its homotopy along
the same embedding. Naturality for open inclusions gives both support
conditions, including the boundary between degrees zero and minus one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open TopologicalSpace QHD.Deformation.RationalHomology
open scoped Simplicial

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

variable (V : TopCat.{0})

abbrev sdQ : chains V ⟶ chains V :=
  HomologicalComplex.extendMap (V.singularChainComplexSd (R := ModuleCat.of ℚ ℚ))
    ComplexShape.embeddingUpNat.op

abbrev prismQ :
    Homotopy (HomologicalComplex.extendMap (𝟙 (singularQ.obj V))
      ComplexShape.embeddingUpNat.op) (sdQ V) :=
  (V.singularChainComplexHomotopyIdSd (R := ModuleCat.of ℚ ℚ)).extend
    ComplexShape.embeddingUpNat.op

theorem prismQ_boundary (i : ℤ) (z : (chains V).X i) :
    z - (sdQ V).f i z =
      (chains V).d (i+1) i ((prismQ V).hom i (i+1) z) +
        (prismQ V).hom (i-1) i (boundaryQ V i z) := by
  have step : 𝟙 ((chains V).X i) - (sdQ V).f i =
      (chains V).d i (i-1) ≫ (prismQ V).hom (i-1) i +
        (prismQ V).hom i (i+1) ≫ (chains V).d (i+1) i := by
    calc
      _ = (HomologicalComplex.extendMap (𝟙 (singularQ.obj V))
            ComplexShape.embeddingUpNat.op).f i - (sdQ V).f i := by
        rw [HomologicalComplex.extendMap_id_f]
      _ = (Homotopy.nullHomotopicMap (prismQ V).hom).f i :=
        congrArg (fun f : chains V ⟶ chains V => f.f i) (prismQ V).sub_eq_nullHomotopicMap
      _ = _ := Homotopy.nullHomotopicMap_f (ComplexShape.down_mk (i+1) i rfl)
        (ComplexShape.down_mk i (i-1) (by omega)) _
  have h := congrArg (fun f : (chains V).X i ⟶ (chains V).X i => f z) step
  change z - (sdQ V).f i z = (prismQ V).hom (i-1) i (boundaryQ V i z) +
    (chains V).d (i+1) i ((prismQ V).hom i (i+1) z) at h
  exact h.trans (add_comm _ _)

variable {V} {W : TopCat.{0}}

theorem sdQ_natural (f : V ⟶ W) (i : ℤ) :
    (HomologicalComplex.extendMap (singularQ.map f) ComplexShape.embeddingUpNat.op).f i ≫
      (sdQ W).f i =
    (sdQ V).f i ≫
      (HomologicalComplex.extendMap (singularQ.map f) ComplexShape.embeddingUpNat.op).f i := by
  let e := ComplexShape.embeddingUpNat.op
  have nat : singularQ.map f ≫ W.singularChainComplexSd =
      V.singularChainComplexSd ≫ singularQ.map f :=
    (singularChainComplexFunctorSd (ModuleCat.of ℚ ℚ)).naturality f
  have he := congrArg (fun g : singularQ.obj V ⟶ singularQ.obj W =>
    HomologicalComplex.extendMap g e) nat
  rw [HomologicalComplex.extendMap_comp, HomologicalComplex.extendMap_comp] at he
  exact congrArg (fun g : chains V ⟶ chains W => g.f i) he

theorem prismQ_natural (f : V ⟶ W) (i j : ℤ) :
    (HomologicalComplex.extendMap (singularQ.map f) ComplexShape.embeddingUpNat.op).f i ≫
      (prismQ W).hom i j =
    (prismQ V).hom i j ≫
      (HomologicalComplex.extendMap (singularQ.map f) ComplexShape.embeddingUpNat.op).f j := by
  let e := ComplexShape.embeddingUpNat.op
  by_cases hi : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := hi
    by_cases hj : ∃ m, e.f m = j
    · obtain ⟨m, hm⟩ := hj
      have nat : (singularQ.map f).f n ≫
          (W.singularChainComplexHomotopyIdSd (R := ModuleCat.of ℚ ℚ)).hom n m =
          (V.singularChainComplexHomotopyIdSd (R := ModuleCat.of ℚ ℚ)).hom n m ≫
            (singularQ.map f).f m :=
        TopCat.singularChainComplexHomotopyIdSd_hom_naturality f n m
      unfold prismQ
      rw [HomologicalComplex.extendMap_f _ e hn, HomologicalComplex.extendMap_f _ e hm,
        Homotopy.extend_hom_eq _ e hn hm, Homotopy.extend_hom_eq _ e hn hm]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% nat]
    · exact ((singularQ.obj W).isZero_extend_X e j (fun m h => hj ⟨m, h⟩)).eq_of_tgt _ _
  · exact ((singularQ.obj V).isZero_extend_X e i (fun n h => hi ⟨n, h⟩)).eq_of_src _ _

theorem included_mem_small (U : V → Opens V) (x : V) (i : ℤ)
    (z : (chains ((Opens.toTopCat V).obj (U x))).X i) :
    includedChains V (U x) i z ∈ small V U i := by
  have h : LinearMap.range (includedChains V (U x) i).hom ≤ small V U i :=
    le_iSup (fun y => LinearMap.range (includedChains V (U y) i).hom) x
  exact h ⟨z, rfl⟩

theorem natural_preserves_small (U : V → Opens V) (i j : ℤ)
    (F : ∀ X : TopCat.{0}, (chains X).X i ⟶ (chains X).X j)
    (nat : ∀ A : Opens V, includedChains V A i ≫ F V =
      F ((Opens.toTopCat V).obj A) ≫ includedChains V A j) :
    ∀ z ∈ small V U i, F V z ∈ small V U j := by
  suffices small V U i ≤ (small V U j).comap (F V).hom from fun _ hz => this hz
  refine iSup_le ?_
  intro x z hz
  obtain ⟨w, rfl⟩ := hz
  let X := (Opens.toTopCat V).obj (U x)
  have he : F V (includedChains V (U x) i w) = includedChains V (U x) j (F X w) :=
    congrArg (fun g : (chains X).X i ⟶ (chains V).X j => g w) (nat (U x))
  change F V (includedChains V (U x) i w) ∈ small V U j
  rw [he]
  exact included_mem_small U x j _

theorem sdQ_small (U : V → Opens V) (i : ℤ) :
    ∀ z ∈ small V U i, (sdQ V).f i z ∈ small V U i :=
  natural_preserves_small U i i (fun X => (sdQ X).f i)
    (fun A => sdQ_natural A.inclusion' i)

theorem prismQ_small (U : V → Opens V) (i j : ℤ) :
    ∀ z ∈ small V U i, (prismQ V).hom i j z ∈ small V U j :=
  natural_preserves_small U i j (fun X => (prismQ X).hom i j)
    (fun A => prismQ_natural A.inclusion' i j)

end QHD.StacksBridge.HodgeComparison
