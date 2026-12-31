import QHD.StacksBridge.AnalyticPullbackFrames
import Mathlib.Data.Fin.Tuple.Basic

/-! # Frames adapted to a short exact sequence of bundles -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

section Linear

variable {R : Type} [CommRing R] {M N P : Type}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
  {n t : ℕ}

theorem frame_linear (i : M →ₗ[R] N) (s : Fin n → M) (c : Fin n → R) :
    i (frameMap R s c) = frameMap R (fun j => i (s j)) c := by
  change i (∑ j, c j • s j) = ∑ j, c j • i (s j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => i.map_smul _ _

theorem frame_append (u : Fin n → N) (v : Fin t → N) (a : Fin n → R) (b : Fin t → R) :
    frameMap R (Fin.append u v) (Fin.append a b) = frameMap R u a + frameMap R v b := by
  change (∑ j, Fin.append a b j • Fin.append u v j) =
    (∑ j, a j • u j) + ∑ j, b j • v j
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem frame_append_lift (i : M →ₗ[R] N) (p : N →ₗ[R] P)
    (hi : Function.Injective i) (h : Function.Exact i p)
    (s : Fin n → M) (u : Fin t → N) (hs : Function.Bijective (frameMap R s))
    (hu : Function.Bijective (frameMap R (fun j => p (u j)))) :
    Function.Bijective (frameMap R (Fin.append (fun j => i (s j)) u)) := by
  let L := frameMap R (Fin.append (fun j => i (s j)) u)
  have e (a : Fin n → R) (b : Fin t → R) :
      L (Fin.append a b) = i (frameMap R s a) + frameMap R u b := by
    unfold L
    rw [frame_append, frame_linear]
  have proj (a : Fin n → R) (b : Fin t → R) :
      p (L (Fin.append a b)) = frameMap R (fun j => p (u j)) b := by
    have hz : p (i (frameMap R s a)) = 0 := (h _).mpr ⟨_,rfl⟩
    rw [e, map_add, hz, zero_add, frame_linear]
  constructor
  · intro c d hcd
    let a (z : Fin (n + t) → R) := fun j : Fin n => z (Fin.castAdd t j)
    let b (z : Fin (n + t) → R) := fun j : Fin t => z (Fin.natAdd n j)
    have splitAt (z : Fin (n + t) → R) : Fin.append (a z) (b z) = z :=
      Fin.append_castAdd_natAdd
    have he : L (Fin.append (a c) (b c)) = L (Fin.append (a d) (b d)) := by
      rw [splitAt, splitAt]
      exact hcd
    have hp := congrArg p he
    rw [proj, proj] at hp
    have hb := hu.1 hp
    rw [e, e, hb] at he
    have ha := hs.1 (hi (add_right_cancel he))
    exact (splitAt c).symm.trans ((congrArg₂ Fin.append ha hb).trans (splitAt d))
  · intro y
    obtain ⟨b,hb⟩ := hu.2 (p y)
    have he : p (y - frameMap R u b) = 0 := by
      rw [map_sub, frame_linear, hb, sub_self]
    obtain ⟨x,hx⟩ := (h _).mp he
    obtain ⟨a,ha⟩ := hs.2 x
    refine ⟨Fin.append a b, (e a b).trans ?_⟩
    rw [ha, hx, sub_add_cancel]

theorem injective_of_initial_frame (i : M →ₗ[R] N)
    (s : Fin n → M) (u : Fin t → N)
    (hs : Function.Surjective (frameMap R s))
    (h : Function.Injective (frameMap R (Fin.append (fun j => i (s j)) u))) :
    Function.Injective i := by
  intro x y he
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  have hc : Fin.append a (0 : Fin t → R) = Fin.append b (0 : Fin t → R) := by
    apply h
    rw [frame_append, frame_append, ← frame_linear i s a, ← frame_linear i s b, he]
  have hab : a = b := by
    funext j
    simpa only [Fin.append_left] using congrFun hc (Fin.castAdd t j)
  rw [hab]

theorem append_through {A B : Type} (l : A → B) (s : Fin n → A) (u : Fin t → A) :
    (fun j => l (Fin.append s u j)) = Fin.append (fun j => l (s j)) (fun j => l (u j)) := by
  let z := fun j => l (Fin.append s u j)
  have e : Fin.append (fun j => z (Fin.castAdd t j)) (fun j => z (Fin.natAdd n j)) = z :=
    Fin.append_castAdd_natAdd
  simpa only [z, Fin.append_left, Fin.append_right] using e.symm

end Linear

section Algebraic

variable {Y : Scheme.{0}} {F G H : Y.Modules} {n t : ℕ} {U : Y.Opens}
  {i : F ⟶ G} {p : G ⟶ H} {w : i ≫ p = 0}

theorem adapted_regularFrame (h : (ShortComplex.mk i p w).ShortExact)
    (s : Fin n → Γ(F,U)) (u : Fin t → Γ(G,U))
    (hs : IsRegularFrame F U s) (hu : IsRegularFrame H U (fun j => p.app U (u j))) :
    IsRegularFrame G U (Fin.append (fun j => i.app U (s j)) u) := by
  letI : CategoryTheory.Mono i := h.mono_f
  intro W k
  have ea := append_through (fun z => regularRes G k z) (fun j => i.app U (s j)) u
  have ei : (fun j => regularRes G k (i.app U (s j))) =
      fun j => i.app W (regularRes F k (s j)) :=
    funext fun j => (OpenCech.app_res i k (s j)).symm
  have ep : (fun j => p.app W (regularRes G k (u j))) =
      fun j => regularRes H k (p.app U (u j)) :=
    funext fun j => OpenCech.app_res p k (u j)
  rw [ea, ei]
  have he : Function.Bijective (frameMap Γ(Y,W) (fun j => p.app W (regularRes G k (u j)))) := by
    rw [ep]
    exact hu W k
  exact frame_append_lift ((OpenCech.ev Y W).map i).hom ((OpenCech.ev Y W).map p).hom
    (OpenCech.inj_app i W) (OpenCech.exact_app h W)
    (fun j => regularRes F k (s j)) (fun j => regularRes G k (u j)) (hs W k) he

theorem exists_adapted_regularFrame (h : (ShortComplex.mk i p w).ShortExact)
    (hf : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (hh : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} H t) (y : Y) :
    ∃ (U : Y.Opens), y ∈ U ∧ ∃ (s : Fin n → Γ(F,U)) (u : Fin t → Γ(G,U)),
      IsRegularFrame F U s ∧ IsRegularFrame G U (Fin.append (fun j => i.app U (s j)) u) := by
  letI := hf
  letI := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F n
  letI : F.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree F
  obtain ⟨A,hyA,s,hs⟩ := exists_regularFrame F n hf y
  obtain ⟨B,hyB,v,hv⟩ := exists_regularFrame H t hh y
  obtain ⟨U,hU,hy,k⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ A ⊓ B from ⟨hyA,hyB⟩)
  have a : U ≤ A := (show U ≤ A ⊓ B from k).trans inf_le_left
  have b : U ≤ B := (show U ≤ A ⊓ B from k).trans inf_le_right
  have lift : Function.Surjective (p.app U) := OpenCech.lift_affine h hU
  choose u hu using fun j => lift (regularRes H b (v j))
  have hs' := regularFrame_restrict F hs a
  refine ⟨U,hy,_,u,hs',adapted_regularFrame h _ _ hs' ?_⟩
  rw [funext hu]
  exact regularFrame_restrict H hv b

end Algebraic

end QHD.StacksBridge.Analytification
