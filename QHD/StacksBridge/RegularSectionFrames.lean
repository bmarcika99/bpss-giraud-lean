import QHD.StacksBridge.ComparisonFrameAlgebra
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import StacksFrontier.Topology.Sheaves.Modules.LocallyFree

/-! # A single algebraic frame on every subopen of a trivialization -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{0}} (F : Y.Modules) {U W : Y.Opens} {n : ℕ}

abbrev regularRes (j : W ≤ U) (s : Γ(F,U)) : Γ(F,W) :=
  F.presheaf.map (homOfLE j).op s

def IsRegularFrame (U : Y.Opens) (s : Fin n → Γ(F,U)) : Prop :=
  ∀ (W : Y.Opens) (j : W ≤ U),
    Function.Bijective (frameMap Γ(Y,W) (fun i => regularRes F j (s i)))

theorem regularFrame_restrict {s : Fin n → Γ(F,U)} (hs : IsRegularFrame F U s)
    (j : W ≤ U) : IsRegularFrame F W (fun i => regularRes F j (s i)) := by
  intro Z k
  have e : (fun i => regularRes F k (regularRes F j (s i))) =
      fun i => regularRes F (k.trans j) (s i) :=
    funext fun i => (F.val.map_comp_apply (homOfLE j).op (homOfLE k).op (s i)).symm
  rw [e]
  exact hs Z (k.trans j)

theorem regularFrame_bijective {s : Fin n → Γ(F,U)} (hs : IsRegularFrame F U s) :
    Function.Bijective (frameMap Γ(Y,U) s) := by
  have e : (fun i => regularRes F (le_refl U) (s i)) = s := by
    funext i
    change F.presheaf.map (𝟙 (op U)) (s i) = s i
    exact CategoryTheory.Functor.map_id_apply F.presheaf (op U) (s i)
  have h := hs U le_rfl
  rwa [e] at h

open Stacks.SheafOfModules in
theorem regularFrame_of_free {ι : Type} (e : ι ≃ Fin n) (s : ι → Γ(F,U))
    (h : IsIso (freeToOver F (U := U) s)) :
    IsRegularFrame F U (fun j => s (e.symm j)) := by
  classical
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  intro W j
  let f : W ⟶ U := homOfLE j
  let V := Over.mk f
  let G := _root_.SheafOfModules.forget.{0} (Y.ringCatSheaf.over U) ⋙
    PresheafOfModules.evaluation _ (op V)
  let l := (G.mapIso (asIso (freeToOver F (U := U) s))).toLinearEquiv
  have hc : Function.Bijective (ofCoords (R := Y.ringCatSheaf) (ι := ι) f) :=
    Function.bijective_iff_has_inverse.mpr
      ⟨coords (R := Y.ringCatSheaf) (ι := ι) f, coords_ofCoords f, ofCoords_coords f⟩
  let re : (Fin n → Γ(Y,W)) ≃ (ι → Γ(Y,W)) :=
    { toFun := fun c i => c (e i)
      invFun := fun c i => c (e.symm i)
      left_inv := fun c => funext fun j => congrArg c (e.apply_symm_apply j)
      right_inv := fun c => funext fun i => congrArg c (e.symm_apply_apply i) }
  have eq : (fun c : Fin n → Γ(Y,W) =>
      l (ofCoords (R := Y.ringCatSheaf) f (re c))) =
      ⇑(frameMap Γ(Y,W) (fun i => regularRes F j (s (e.symm i)))) := by
    funext c
    refine (freeToOver_app_ofCoords F s f (re c)).trans ?_
    change (∑ i : ι, c (e i) • regularRes F j (s i)) =
      ∑ i : Fin n, c i • regularRes F j (s (e.symm i))
    rw [← Equiv.sum_comp e (fun i => c i • regularRes F j (s (e.symm i)))]
    simp only [Equiv.symm_apply_apply]
  rw [← eq]
  exact l.bijective.comp (hc.comp re.bijective)

theorem exists_regularFrame (n : ℕ)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n) (y : Y) :
    ∃ (U : Y.Opens), y ∈ U ∧ ∃ s : Fin n → Γ(F,U), IsRegularFrame F U s := by
  obtain ⟨q, hq, hr⟩ := hF.exists_isFiniteLocallyFreeOfRankData
  obtain ⟨i, hi⟩ := ((_root_.Opens.coversTop_iff Y q.X).mp q.coversTop).exists_mem y
  obtain ⟨e⟩ := hr i
  let s (j : (q.generators i).I) : Γ(F,q.X i) :=
    ((q.generators i).s j).eval (op (Over.mk (𝟙 (q.X i))))
  have he : (q.generators i).π = Stacks.SheafOfModules.freeToOver F (U := q.X i) s :=
    Stacks.SheafOfModules.freeHomEquiv_symm_eq_freeToOver F (q.generators i).s
  refine ⟨q.X i, hi, _, regularFrame_of_free F e s ?_⟩
  rw [← he]
  exact hq.isIso i

end QHD.StacksBridge.Analytification
