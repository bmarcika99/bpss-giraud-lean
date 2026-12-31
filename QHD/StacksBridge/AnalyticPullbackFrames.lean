import QHD.StacksBridge.AnalyticPullbackCoordinates

/-! # Frames on the ringed-space pullback

The regular coordinates, transported by adjunction, recover an analytic
section after restriction to the frame domain. On each smaller open
they also recover the individual coefficients.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules}
  {U W T : Y.Opens} {n : ℕ} {s : Fin n → Γ(F,U)}
variable {A B : Opens V}

abbrev pulledBasis (s : Fin n → Γ(F,U)) (k : B ≤ holoOpen f U) (i : Fin n) :
    analyticSections (pullModule f F) B :=
  secRes (pullModule f F) k (pullSection f U (s i))

def pullCoeff (hs : IsRegularFrame F U s) (i : Fin n) (B : Opens V) :
    analyticSections (pullModule f F) B →ₛₗ[restrictHolo
      (inf_le_left : B ⊓ holoOpen f U ≤ B)] ↥(holoRing (B ⊓ holoOpen f U)) where
  toFun := secMap (pullCoordinate f hs i) B
  map_add' := (secMap (pullCoordinate f hs i) B).map_add
  map_smul' := (secMap (pullCoordinate f hs i) B).map_smul

theorem pullCoeff_res (hs : IsRegularFrame F U s) (i : Fin n) (l : A ≤ B)
    (x : analyticSections (pullModule f F) B) :
    pullCoeff f hs i A (secRes (pullModule f F) l x) =
      restrictHolo (inf_le_inf l (le_refl (holoOpen f U))) (pullCoeff f hs i B x) :=
  secMap_res (pullCoordinate f hs i) l x

theorem pullCoeff_basis (hs : IsRegularFrame F U s) (i j : Fin n)
    (k : B ≤ holoOpen f U) :
    pullCoeff f hs i B (pulledBasis f s k j) = if i = j then 1 else 0 := by
  have h : pullCoeff f hs i (holoOpen f U) (pullSection f U (s j)) =
      if i = j then 1 else 0 := pullCoordinate_basis f hs i j
  unfold pulledBasis
  rw [pullCoeff_res, h]
  split <;> simp

def reconstructAt (hs : IsRegularFrame F U s) (B : Opens V) :
    analyticSections (pullModule f F) B →ₛₗ[restrictHolo (inf_le_left : B ⊓ holoOpen f U ≤ B)]
      analyticSections (pullModule f F) (B ⊓ holoOpen f U) where
  toFun x := frameMap ↥(holoRing (B ⊓ holoOpen f U)) (pulledBasis f s inf_le_right)
    (fun i => pullCoeff f hs i B x)
  map_add' x y := by
    have e : (fun i => pullCoeff f hs i B (x + y)) =
        (fun i => pullCoeff f hs i B x) + (fun i => pullCoeff f hs i B y) :=
      funext fun i => (pullCoeff f hs i B).map_add x y
    rw [e, map_add]
  map_smul' a x := by
    have e : (fun i => pullCoeff f hs i B (a • x)) =
        restrictHolo (inf_le_left : B ⊓ holoOpen f U ≤ B) a •
        (fun i => pullCoeff f hs i B x) :=
      funext fun i => (pullCoeff f hs i B).map_smulₛₗ a x
    rw [e, map_smul]

theorem reconstructAt_res (hs : IsRegularFrame F U s) (j : A ≤ B)
    (x : analyticSections (pullModule f F) B) :
    reconstructAt f hs A (secRes (pullModule f F) j x) =
      secRes (pullModule f F) (inf_le_inf j (le_refl (holoOpen f U))) (reconstructAt f hs B x) := by
  let D := holoOpen f U
  let l := inf_le_inf j (le_refl D)
  have he := image_frameMap (secRes (pullModule f F) l)
    (pulledBasis f s (inf_le_right : B ⊓ D ≤ D)) (fun i => pullCoeff f hs i B x)
  have hb : (fun i => secRes (pullModule f F) l
      (pulledBasis f s (inf_le_right : B ⊓ D ≤ D) i)) =
        pulledBasis f s (inf_le_right : A ⊓ D ≤ D) :=
    funext fun i => secRes_comp (pullModule f F) l inf_le_right (pullSection f U (s i))
  have hc : (fun i => restrictHolo l (pullCoeff f hs i B x)) =
      (fun i => pullCoeff f hs i A (secRes (pullModule f F) j x)) :=
    funext fun i => (pullCoeff_res f hs i j x).symm
  rw [hb, hc] at he
  exact he.symm

def reconstruct (hs : IsRegularFrame F U s) :
    pullModule f F ⟶ meetModule (pullModule f F) (holoOpen f U) :=
  meetHom (M := pullModule f F) (N := pullModule f F) (holoOpen f U)
    (reconstructAt f hs) (fun j x => reconstructAt_res f hs j x)

theorem reconstruct_eq_restriction (hs : IsRegularFrame F U s) :
    reconstruct f hs = meetRestriction (pullModule f F) (holoOpen f U) := by
  apply pullHom_ext f (F := F)
  intro W x
  let k : W ⊓ U ≤ W := inf_le_left
  let j : W ⊓ U ≤ U := inf_le_right
  let y := regularRes F k x
  let c := (regBasis hs j).symm y
  have ec : frameMap Γ(Y,W ⊓ U) (fun i => regularRes F j (s i)) c = y :=
    (regBasis hs j).apply_symm_apply y
  have e := image_frameMap (pullSection f (F := F) (W ⊓ U))
    (fun i => regularRes F j (s i)) c
  rw [ec] at e
  have eb : (fun i => pullSection f (W ⊓ U) (regularRes F j (s i))) =
      pulledBasis f s (holoIncl f j) :=
    funext fun i => (pullSection_res f j (s i)).symm
  have ea : (fun i => holomorphicValue f (W ⊓ U) (c i)) =
      fun i => pullCoeff f hs i (holoOpen f W) (pullSection f W x) :=
    funext fun i => (pullCoordinate_unit f hs i W x).symm
  rw [eb, ea] at e
  exact e.symm.trans (pullSection_res f k x).symm

theorem pulledBasis_surjective (hs : IsRegularFrame F U s) (k : B ≤ holoOpen f U) :
    Function.Surjective (frameMap ↥(holoRing B) (pulledBasis f s k)) := by
  intro x
  let D := holoOpen f U
  let l : B ≤ B ⊓ D := le_inf le_rfl k
  refine ⟨fun i => restrictHolo l (pullCoeff f hs i B x), ?_⟩
  have he : frameMap ↥(holoRing (B ⊓ D)) (pulledBasis f s inf_le_right)
      (fun i => pullCoeff f hs i B x) =
        secRes (pullModule f F) (inf_le_left : B ⊓ D ≤ B) x :=
    congrArg (fun t : pullModule f F ⟶ meetModule (pullModule f F) D =>
      secMap t B x) (reconstruct_eq_restriction f hs)
  have h := congrArg (secRes (pullModule f F) l) he
  have hb : (fun i => secRes (pullModule f F) l
      (pulledBasis f s (inf_le_right : B ⊓ D ≤ D) i)) = pulledBasis f s k :=
    funext fun i => secRes_comp (pullModule f F) l inf_le_right (pullSection f U (s i))
  rw [image_frameMap, hb, secRes_comp, secRes_self] at h
  exact h

theorem pullCoeff_expansion (hs : IsRegularFrame F U s) (k : B ≤ holoOpen f U)
    (c : Fin n → holoRing B) (i : Fin n) :
    pullCoeff f hs i B (frameMap ↥(holoRing B) (pulledBasis f s k) c) =
      restrictHolo (inf_le_left : B ⊓ holoOpen f U ≤ B) (c i) := by
  rw [image_frameMap]
  change (∑ j, restrictHolo (inf_le_left : B ⊓ holoOpen f U ≤ B) (c j) •
    pullCoeff f hs i B (pulledBasis f s k j)) = _
  rw [Finset.sum_eq_single i]
  · rw [pullCoeff_basis, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ h
    rw [pullCoeff_basis, if_neg (Ne.symm h), smul_zero]
  · simp

theorem pulledBasis_bijective (hs : IsRegularFrame F U s) (k : B ≤ holoOpen f U) :
    Function.Bijective (frameMap ↥(holoRing B) (pulledBasis f s k)) := by
  refine ⟨?_, pulledBasis_surjective f hs k⟩
  intro c d h
  funext i
  have e := pullCoeff_expansion f hs k c i
  rw [h, pullCoeff_expansion] at e
  exact (congrArg (restrictHolo (le_inf (le_refl B) k)) e).symm

theorem pullUnit_frames :
    BundleFrames f (M := pullModule f F) (pullUnit f F) n := by
  intro U s hs
  have e : pulledBasis f s (le_refl (holoOpen f U)) =
      fun i => pullSection f U (s i) :=
    funext fun i => secRes_self (pullModule f F) _
  have h := pulledBasis_bijective f hs (le_refl (holoOpen f U))
  rw [e] at h
  exact h

end QHD.StacksBridge.Analytification
