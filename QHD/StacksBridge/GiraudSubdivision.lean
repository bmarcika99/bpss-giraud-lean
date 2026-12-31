import QHD.StacksBridge.SingularPrism
import QHD.StacksBridge.Subdivision.SmallSimplices

/-! # Small rational singular chains in the BPSS comparison

Project to the quotient by the small chains. The explicit signed
subdivision formula vanishes there once every subsimplex lands in a
member of the cover. The chains that eventually become small form a
submodule, so it suffices to check this on the simplex summands.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open TopologicalSpace QHD.Deformation.RationalHomology
open scoped Simplicial

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

/-- A finite sum can use a common iterate because the submodule is stable. -/
def eventuallyIn {M : Type} [AddCommGroup M] [Module ℚ M] (f : M →ₗ[ℚ] M)
    (P : Submodule ℚ M) (hf : ∀ z ∈ P, f z ∈ P) : Submodule ℚ M := by
  have stable (k : ℕ) (z : M) (hz : z ∈ P) : f^[k] z ∈ P := by
    induction k with
    | zero => exact hz
    | succ k ih => rw [Function.iterate_succ_apply']; exact hf _ ih
  refine {
    carrier := {z | ∃ k : ℕ, f^[k] z ∈ P}
    zero_mem' := ⟨0, P.zero_mem⟩
    add_mem' := ?_
    smul_mem' := ?_ }
  · rintro z w ⟨k, hk⟩ ⟨l, hl⟩
    have hadd (m : ℕ) : f^[m] (z + w) = f^[m] z + f^[m] w := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, map_add]
    refine ⟨k + l, ?_⟩
    rw [hadd]
    apply P.add_mem
    · rw [Nat.add_comm k l, Function.iterate_add_apply]
      exact stable l _ hk
    · rw [Function.iterate_add_apply]
      exact stable k _ hl
  · rintro a z ⟨k, hk⟩
    have hsmul (m : ℕ) : f^[m] (a • z) = a • f^[m] z := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [Function.iterate_succ_apply', ih, map_smul]
    refine ⟨k, ?_⟩
    rw [hsmul]
    exact P.smul_mem a hk

variable (V : TopCat.{0})

abbrev singularDegreeIso (n : ℕ) : (chains V).X (n : ℤ) ≅ (singularQ.obj V).X n :=
  (singularQ.obj V).extendXIso ComplexShape.embeddingUpNat.op (i := n) rfl

theorem included_cast (A : Opens V) (n : ℕ)
    (z : (singularQ.obj ((Opens.toTopCat V).obj A)).X n) :
    includedChains V A n ((singularDegreeIso ((Opens.toTopCat V).obj A) n).inv z) =
      (singularDegreeIso V n).inv ((singularQ.map A.inclusion').f n z) := by
  have h : ComplexShape.embeddingUpNat.op.f n = (n : ℤ) := rfl
  unfold includedChains singularDegreeIso
  rw [HomologicalComplex.extendMap_f _ _ h]
  simp only [ModuleCat.comp_apply, ModuleCat.hom_inv_apply]

theorem sdQ_iterate (n k : ℕ) (z : (singularQ.obj V).X n) :
    ((sdQ V).f (n : ℤ))^[k] ((singularDegreeIso V n).inv z) =
    (singularDegreeIso V n).inv
      ((V.singularChainComplexSdIter (R := ModuleCat.of ℚ ℚ) k).f n z) := by
  induction k with
  | zero =>
    rw [TopCat.singularChainComplexSdIter_zero] <;> rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, TopCat.singularChainComplexSdIter_succ,
      HomologicalComplex.comp_f]
    have h : ComplexShape.embeddingUpNat.op.f n = (n : ℤ) := rfl
    unfold sdQ singularDegreeIso
    rw [HomologicalComplex.extendMap_f _ _ h]
    simp only [ModuleCat.comp_apply, ModuleCat.hom_inv_apply]

abbrev degreeProjection (n : ℕ) (P : Submodule ℚ ((chains V).X (n : ℤ))) :=
  (singularDegreeIso V n).inv ≫ ModuleCat.ofHom P.mkQ

theorem projection_zero_iff (n : ℕ) (P : Submodule ℚ ((chains V).X (n : ℤ)))
    (f : ModuleCat.of ℚ ℚ ⟶ (singularQ.obj V).X n) :
    f ≫ degreeProjection V n P = 0 ↔
      ∀ a : ℚ, (singularDegreeIso V n).inv (f a) ∈ P := by
  constructor
  · intro h a
    exact (Submodule.Quotient.mk_eq_zero P).mp
      (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) a)
  · intro h
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun a => (Submodule.Quotient.mk_eq_zero P).mpr (h a))

variable {V} (U : V → Opens V) {n : ℕ}

/-- Factor the simplex through an actual open inclusion so its image is
in the corresponding summand of the submodule used by GermKernel. -/
theorem small_simplex_zero (s : (TopCat.toSSet.obj V) _⦋n⦌) (x : V)
    (hx : Set.range (TopCat.toSSetObjEquiv _ _ s) ⊆ (U x : Set V)) :
    V.ιSingularChainComplex (R := ModuleCat.of ℚ ℚ) s ≫
      degreeProjection V n (small V U n) = 0 := by
  let W := (Opens.toTopCat V).obj (U x)
  obtain ⟨t, rfl⟩ : ∃ t : (TopCat.toSSet.obj W) _⦋n⦌,
      (TopCat.toSSet.map (U x).inclusion').app _ t = s := by
    obtain ⟨g, rfl⟩ := (TopCat.toSSetObjEquiv _ _).symm.surjective s
    rw [Equiv.apply_symm_apply] at hx
    exact ⟨(TopCat.toSSetObjEquiv W _).symm
      ⟨fun y => ⟨g y, hx (Set.mem_range_self y)⟩, by fun_prop⟩, rfl⟩
  rw [← TopCat.ι_singularChainComplexMap (U x).inclusion' (R := ModuleCat.of ℚ ℚ) t]
  apply (projection_zero_iff V n (small V U n) _).mpr
  intro a
  let w := W.ιSingularChainComplex (R := ModuleCat.of ℚ ℚ) t a
  change (singularDegreeIso V n).inv ((singularQ.map (U x).inclusion').f n w) ∈ _
  rw [← included_cast]
  exact included_mem_small U x _ _

theorem subdivided_simplex_zero (hu : ∀ x, x ∈ U x)
    (s : (TopCat.toSSet.obj V) _⦋n⦌) :
    ∃ k : ℕ, (V.ιSingularChainComplex (R := ModuleCat.of ℚ ℚ) s ≫
      (V.singularChainComplexSdIter k).f n) ≫ degreeProjection V n (small V U n) = 0 := by
  have cover : (⋃ x, interior (U x : Set V)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    rw [(U x).isOpen.interior_eq]
    exact hu x
  obtain ⟨k, hk⟩ := TopCat.exists_sdIter_subordinate
    (U := fun x => (U x : Set V)) cover s
  refine ⟨k, ?_⟩
  rw [TopCat.ι_singularChainComplexSdIter_f, Preadditive.sum_comp]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨x, hx⟩ := hk σ
  rw [Linear.units_smul_comp, small_simplex_zero U _ x hx, smul_zero]

theorem sdQ_eventually_small (hu : ∀ x, x ∈ U x) (i : ℤ) (z : (chains V).X i) :
    ∃ k : ℕ, ((sdQ V).f i)^[k] z ∈ small V U i := by
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    let P := small V U (n : ℤ)
    let T := eventuallyIn ((sdQ V).f (n : ℤ)).hom P (sdQ_small U n)
    have h : degreeProjection V n T = 0 := by
      apply TopCat.singularChainComplexX_hom_ext (X := V) (R := ModuleCat.of ℚ ℚ) (n := n)
      intro s
      rw [comp_zero]
      apply (projection_zero_iff V n T _).mpr
      intro a
      obtain ⟨k, hk⟩ := subdivided_simplex_zero U hu s
      refine ⟨k, ?_⟩
      change ((sdQ V).f (n : ℤ))^[k]
        ((singularDegreeIso V n).inv (V.ιSingularChainComplex (R := ModuleCat.of ℚ ℚ) s a)) ∈ P
      rw [sdQ_iterate]
      exact (projection_zero_iff V n P _).mp hk a
    have hz : (singularDegreeIso V n).inv ((singularDegreeIso V n).hom z) ∈ T :=
      (Submodule.Quotient.mk_eq_zero T).mp
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h) ((singularDegreeIso V n).hom z))
    rw [ModuleCat.inv_hom_apply] at hz
    exact hz
  · letI : Subsingleton ((chains V).X i) :=
      ModuleCat.subsingleton_of_isZero
        ((singularQ.obj V).isZero_extend_X ComplexShape.embeddingUpNat.op i
          (fun n => show (n : ℤ) ≠ i by omega))
    refine ⟨0, ?_⟩
    rw [Subsingleton.elim z 0]
    exact (small V U i).zero_mem

/-- Barycentric subdivision supplies the small-chain hypothesis on every
space, independently of compactness, separation or local contractibility. -/
theorem subdivision (V : TopCat.{0}) : Subdivision V := by
  refine ⟨sdQ V, fun i => ((prismQ V).hom i (i+1)).hom,
    fun i => ((prismQ V).hom (i-1) i).hom, prismQ_boundary V, ?_⟩
  intro U hu i
  exact ⟨sdQ_small U i, prismQ_small U (i-1) i, sdQ_eventually_small U hu i⟩

end QHD.StacksBridge.HodgeComparison
