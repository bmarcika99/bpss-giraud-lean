import QHD.StacksBridge.SmallSingularChains

/-! # Choosing a singular cochain simplex by simplex

Tag each simplex by the image of one fixed point of the standard simplex.
The tag of a simplex coming from U belongs to U. The coproduct description
of the singular chain module then gives the required linear functional.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace QHD.Deformation.RationalHomology
open scoped Simplicial

variable {V : TopCat.{0}} {L : Type} [Field L] [CharZero L]

abbrev simplexPoint (n : ℕ) (x : (TopCat.toSSet.obj V) _⦋n⦌) : V :=
  (TopCat.toSSetObjEquiv V (Opposite.op ⦋n⦌) x)
    (Classical.choice (inferInstance : Nonempty (Convexity.StdSimplex ℝ (Fin (n + 1)))))

theorem simplexPoint_mem (U : Opens V) (n : ℕ)
    (x : (TopCat.toSSet.obj ((Opens.toTopCat V).obj U)) _⦋n⦌) :
    simplexPoint n ((TopCat.toSSet.map U.inclusion').app _ x) ∈ U := by
  change U.inclusion'.hom (simplexPoint n x) ∈ U
  exact (simplexPoint n x).property

theorem choose_on_simplices (n : ℕ) (a : V → (singularQ.obj V).X n →ₗ[ℚ] L) :
    ∃ b : (singularQ.obj V).X n →ₗ[ℚ] L, ∀ (U : Opens V)
      (t : (singularQ.obj V).X n →ₗ[ℚ] L),
      (∀ y ∈ U, ∀ z, a y ((singularQ.map U.inclusion').f n z) =
        t ((singularQ.map U.inclusion').f n z)) →
      ∀ z, b ((singularQ.map U.inclusion').f n z) = t ((singularQ.map U.inclusion').f n z) := by
  let R := ModuleCat.of ℚ ℚ
  let X := TopCat.toSSet.obj V
  let b : (X.chainComplex R).X n ⟶ ModuleCat.of ℚ L :=
    Sigma.desc (fun x : X _⦋n⦌ =>
      X.ιChainComplex (R := R) x ≫ ModuleCat.ofHom (a (simplexPoint n x)))
  have hb (x : X _⦋n⦌) : X.ιChainComplex (R := R) x ≫ b =
      X.ιChainComplex (R := R) x ≫ ModuleCat.ofHom (a (simplexPoint n x)) := by
    simp only [b, SSet.ιChainComplex, Sigma.ι_desc]
  refine ⟨b.hom, ?_⟩
  intro U t ht z
  let Y := TopCat.toSSet.obj ((Opens.toTopCat V).obj U)
  let f : Y ⟶ X := TopCat.toSSet.map U.inclusion'
  let j := (SSet.chainComplexMap f R).f n
  have he : j ≫ b = j ≫ ModuleCat.ofHom t := by
    apply SSet.chainComplex_hom_ext (X := Y) (R := R) (n := n)
    intro x
    have hj : Y.ιChainComplex (R := R) x ≫ j = X.ιChainComplex (R := R) (f.app _ x) :=
      SSet.ι_chainComplexMap_f (X := Y) (Y := X) (f := f) (R := R) (n := n) x
    let y : V := simplexPoint n (f.app _ x)
    have h : j ≫ ModuleCat.ofHom (a y) = j ≫ ModuleCat.ofHom t := by
      apply ModuleCat.hom_ext
      exact LinearMap.ext (ht y (simplexPoint_mem U n x))
    calc
      _ = X.ιChainComplex (R := R) (f.app _ x) ≫ b := by rw [← Category.assoc, hj]
      _ = Y.ιChainComplex (R := R) x ≫ j ≫ ModuleCat.ofHom (a y) := by
        rw [hb, ← Category.assoc, hj]
      _ = _ := by rw [h]
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp he) z

def AgreesOn (i : ℤ) (U : Opens V) (a b : (chains V).X i →ₗ[ℚ] L) : Prop :=
  ∀ z, a (includedChains V U i z) = b (includedChains V U i z)

theorem agree_shrink {i : ℤ} {U W : Opens V} {a b : (chains V).X i →ₗ[ℚ] L}
    (h : AgreesOn i U a b) (hw : W ≤ U) : AgreesOn i W a b := by
  let j := (Opens.toTopCat V).map (homOfLE hw)
  have he : W.inclusion' = j ≫ U.inclusion' := rfl
  intro z
  unfold includedChains
  rw [he, singularQ.map_comp, HomologicalComplex.extendMap_comp]
  exact h _

theorem choose_on_chains (i : ℤ) (a : V → (chains V).X i →ₗ[ℚ] L) :
    ∃ b : (chains V).X i →ₗ[ℚ] L, ∀ (U : Opens V) (t : (chains V).X i →ₗ[ℚ] L),
      (∀ y ∈ U, AgreesOn i U (a y) t) → AgreesOn i U b t := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let e := ComplexShape.embeddingUpNat.op
    have h : e.f n = (n : ℤ) := rfl
    let r (W : TopCat.{0}) := (singularQ.obj W).extendXIso e h
    obtain ⟨b, hb⟩ := choose_on_simplices n (fun y => (a y).comp (r V).inv.hom)
    refine ⟨b.comp (r V).hom.hom, ?_⟩
    intro U t ht z
    let W := (Opens.toTopCat V).obj U
    have inc (w : (chains W).X (n : ℤ)) :
        includedChains V U n w =
          (r V).inv ((singularQ.map U.inclusion').f n ((r W).hom w)) := by
      unfold includedChains
      rw [HomologicalComplex.extendMap_f _ e h] <;> rfl
    have ht' (y : V) (hy : y ∈ U) (w : (singularQ.obj W).X n) :
        a y ((r V).inv ((singularQ.map U.inclusion').f n w)) =
          t ((r V).inv ((singularQ.map U.inclusion').f n w)) := by
      have hh := ht y hy ((r W).inv w)
      rw [inc, ModuleCat.hom_inv_apply] at hh
      exact hh
    rw [inc]
    change b ((r V).hom ((r V).inv _)) = _
    rw [ModuleCat.hom_inv_apply]
    exact hb U (t.comp (r V).inv.hom) ht' ((r W).hom z)
  · letI : Subsingleton ((chains V).X i) :=
      ModuleCat.subsingleton_of_isZero
        ((singularQ.obj V).isZero_extend_X ComplexShape.embeddingUpNat.op i
          (fun n => show (n : ℤ) ≠ i by omega))
    refine ⟨0, fun U t _ z => ?_⟩
    have h : includedChains V U i z = 0 := Subsingleton.elim _ _
    rw [h, map_zero, map_zero]

end QHD.StacksBridge.HodgeComparison
