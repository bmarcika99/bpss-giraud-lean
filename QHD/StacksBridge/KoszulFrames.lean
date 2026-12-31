import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreePowers
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AlgebraBundleStalk
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # Binary frames and the ranks of the symmetric powers

Use the original rank-two cover both for sections on all smaller opens and
for the monomial frames of the symmetric powers. The rank construction
follows the exterior-power construction in StacksFrontier's ExteriorPowerRank.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

variable {ι : Type u}

theorem degree_two_vars (e : ι ≃ Fin 2) (d : ι →₀ ℕ) :
    d.degree = d (e.symm 0) + d (e.symm 1) := by
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  rw [Finsupp.degree_eq_sum, ← Equiv.sum_comp e.symm (fun i => d i), Fin.sum_univ_two]

/-- A binary monomial of degree n is determined by its first exponent. -/
def binaryDegrees (e : ι ≃ Fin 2) (n : ℕ) :
    {d : ι →₀ ℕ | d.degree = n} ≃ Fin (n + 1) := by
  classical
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  let m (i : Fin (n + 1)) : ι →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => if e j = 0 then i.val else n - i.val)
  have m0 (i : Fin (n + 1)) : m i (e.symm 0) = i.val := by simp [m]
  have m1 (i : Fin (n + 1)) : m i (e.symm 1) = n - i.val := by simp [m]
  have h (d : {d : ι →₀ ℕ | d.degree = n}) : d.val (e.symm 0) + d.val (e.symm 1) = n :=
    (degree_two_vars e d.val).symm.trans d.property
  refine
    { toFun := fun d => ⟨d.val (e.symm 0), by have := h d; omega⟩
      invFun := fun i => ⟨m i, by
        change (m i).degree = n
        rw [degree_two_vars e, m0, m1]
        omega⟩
      left_inv := ?_
      right_inv := fun i => Fin.ext (m0 i) }
  intro d
  apply Subtype.ext
  apply Finsupp.ext
  intro j
  obtain ⟨k, rfl⟩ := e.symm.surjective j
  fin_cases k
  · exact m0 _
  · refine (m1 _).trans ?_
    change n - d.val (e.symm 0) = d.val (e.symm 1)
    have := h d
    omega

variable {X : Scheme.{u}} (E : X.Modules)

abbrev powerAlgebras :=
  _root_.SheafOfModules.algebras (Osharp := X.sheaf) (_root_.Opens.grothendieckTopology X) E

abbrev sym (n : ℕ) : X.Modules := (powerAlgebras E).symmetricPower n

abbrev rawSections :=
  _root_.SheafOfModules.valPresheaf (Osharp := X.sheaf) (_root_.Opens.grothendieckTopology X) E

variable [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]

theorem sym_rank (n : ℕ) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (sym E n) (n + 1) := by
  classical
  obtain ⟨q, hq, hr⟩ := hE.exists_isFiniteLocallyFreeOfRankData
  have B : ∀ i : q.I, _root_.SheafOfModules.free (R := X.ringCatSheaf.over (q.X i))
      {d : (q.generators i).I →₀ ℕ | d.degree = n} ≅ (sym E n).over (q.X i) := fun i =>
    (Stacks.SheafOfModules.symmetricPowerOverFreeIsoOfIsoFree (Osharp := X.sheaf)
      (powerAlgebras E) (q.X i) n ((q.generators i).I) (asIso (q.generators i).π).symm).symm
  have hcard : ∀ i : q.I, Nonempty
      ({d : (q.generators i).I →₀ ℕ | d.degree = n} ≃ Fin (n + 1)) := fun i => by
    obtain ⟨e⟩ := hr i
    exact ⟨binaryDegrees e n⟩
  let q' : _root_.SheafOfModules.LocalGeneratorsData.{u,u,u,u} (sym E n) :=
    { I := q.I
      X := q.X
      coversTop := q.coversTop
      generators := fun i =>
        ⟨{d : (q.generators i).I →₀ ℕ | d.degree = n},
          ((sym E n).over (q.X i)).freeHomEquiv (B i).hom,
          by rw [Equiv.symm_apply_apply]; infer_instance⟩ }
  refine AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.mk.{u,u,u} ?_
  refine Exists.intro q' ?_
  constructor
  · constructor
    intro i
    dsimp only [q', _root_.SheafOfModules.GeneratingSections.π]
    rw [Equiv.symm_apply_apply]
    infer_instance
  · intro i
    change Nonempty ({d : (q.generators i).I →₀ ℕ | d.degree = n} ≃ Fin (n + 1))
    exact hcard i

open Stacks.SheafOfModules in
def frameCoordinates {U : Opens X} (V : Over U) [DecidableEq ι] [Finite ι] :
    ((_root_.SheafOfModules.free (R := X.ringCatSheaf.over U) ι).val.obj (op V)) ≃ₗ[
      (X.ringCatSheaf.over U).obj.obj (op V)] (ι → ↑((X.ringCatSheaf.over U).obj.obj (op V))) :=
  LinearEquiv.ofBijective
    { toFun := freeCoord (S := X.ringCatSheaf.over U) (ι := ι) (op V)
      map_add' := by
        intro a b
        funext i
        exact ((freeProj (S := X.ringCatSheaf.over U) i).val.app (op V)).hom.map_add a b
      map_smul' := by
        intro r a
        funext i
        exact ((freeProj (S := X.ringCatSheaf.over U) i).val.app (op V)).hom.map_smul r a }
    (freeCoord_bijective (S := X.ringCatSheaf.over U) (ι := ι) (op V))

/-- A basis on every subopen, without an affineness condition. -/
theorem binary_frames (x : X) :
    ∃ U : Opens X, x ∈ U ∧ ∀ V : Opens X, V ≤ U →
      Nonempty (Module.Basis (Fin 2) ((X.sheaf.obj ⋙ forget₂ CommRingCat RingCat).obj (op V))
        ((rawSections E).obj (op V))) := by
  classical
  obtain ⟨q, hq, hr⟩ := hE.exists_isFiniteLocallyFreeOfRankData
  obtain ⟨i, hi⟩ : ∃ i, x ∈ q.X i := by
    have hc : IsOpenCover q.X := (_root_.Opens.coversTop_iff X q.X).mp q.coversTop
    have hx : x ∈ (⨆ i, q.X i) := by rw [hc.iSup_eq_top]; exact Opens.mem_top x
    simpa using hx
  obtain ⟨e⟩ := hr i
  letI : Fintype (q.generators i).I := Fintype.ofEquiv _ e.symm
  refine ⟨q.X i, hi, ?_⟩
  intro V hV
  let W : Over (q.X i) := Over.mk (homOfLE hV)
  let A := _root_.SheafOfModules.forget.{u} (X.ringCatSheaf.over (q.X i)) ⋙
    PresheafOfModules.evaluation _ (op W)
  let l := (A.mapIso (asIso (q.generators i).π).symm).toLinearEquiv
  let c := frameCoordinates (X := X) (ι := (q.generators i).I) W
  exact ⟨((Pi.basisFun ((X.ringCatSheaf.over (q.X i)).obj.obj (op W)) (q.generators i).I).map
    (l.trans c).symm).reindex e⟩

end QHD.StacksBridge.Noether
