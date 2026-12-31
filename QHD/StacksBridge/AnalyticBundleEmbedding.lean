import QHD.StacksBridge.AnalyticLowerEmbedding
import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeRank
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelConstantRankGeneral

/-! # Embeddings with locally free quotient

Retain the kernel in the presentation of the dual bundle. Its dual is
the quotient of the desired embedding. The finite family of generators
may be empty, including when a previous quotient has rank zero.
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

open Stacks.AlgebraicGeometry.ReflexiveModules Stacks.Ample

variable {Y : Scheme.{0}}

abbrev BundleRank (F : Y.Modules) (n : ℕ) :=
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n

section Copies

variable {T : Y.Modules} {I : Type} [Fintype I] {b : Bicone (fun _ : I => T)}

theorem component_total (hb : b.IsBilimit) (W : Y.Opens) (x : Γ(b.pt,W)) :
    ∑ i, (b.ι i).app W ((b.π i).app W x) = x := by
  have e := Stacks.SheafOfModules.app_sum Finset.univ
    (fun i => b.π i ≫ b.ι i) (op W) x
  have ht : (∑ i, b.π i ≫ b.ι i).app W x = x := by
    simpa using congrArg (fun g : b.pt ⟶ b.pt => g.app W x) (IsBilimit.total hb)
  exact e.symm.trans ht

theorem lineCopies_coordinates (hb : b.IsBilimit) (W : Y.Opens) (u : Γ(T,W))
    (hu : Function.Bijective (fun a : Γ(Y,W) => a • u)) :
    Function.Bijective (fun c : I → Γ(Y,W) => ∑ i, c i • (b.ι i).app W u) := by
  classical
  have proj (c : I → Γ(Y,W)) (j : I) :
      (b.π j).app W (∑ i, c i • (b.ι i).app W u) = c j • u := by
    change ((b.π j).app W).hom (∑ i, c i • (b.ι i).app W u) = c j • u
    rw [map_sum, Finset.sum_eq_single j]
    · rw [Scheme.Modules.Hom.app_smul]
      change c j • (b.ι j ≫ b.π j).app W u = _
      rw [bicone_ι_π_self] <;> rfl
    · intro i _ h
      rw [Scheme.Modules.Hom.app_smul]
      change c i • (b.ι i ≫ b.π j).app W u = 0
      rw [bicone_ι_π_ne b h]
      rw [← Scheme.Modules.Hom.app_smul]
      exact Stacks.SheafOfModules.zero_app_apply
        (N := T) (P := T) (op W) (c i • u)
    · simp
  constructor
  · intro c d h
    funext j
    apply hu.1
    exact (proj c j).symm.trans ((congrArg ((b.π j).app W) h).trans (proj d j))
  · intro x
    choose c hc using fun j => hu.2 ((b.π j).app W x)
    refine ⟨c, Eq.trans ?_ (component_total hb W x)⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hc i]
    exact (((OpenCech.ev Y W).map (b.ι i)).hom.map_smul (c i) u).symm

theorem lineCopies_rank (hb : b.IsBilimit) (hT : BundleRank T 1) :
    BundleRank (Y := Y) b.pt (Fintype.card I) := by
  classical
  apply isFiniteLocallyFreeOfRank_of_forall_exists_iso_free_over
  intro x
  obtain ⟨U,hx,s,hs⟩ := exists_regularFrame T 1 hT x
  let t (i : I) := (b.ι i).app U (s 0)
  have bij (W : Y.Opens) (j : W ≤ U) :
      Function.Bijective (fun c : I → Γ(Y,W) => ∑ i, c i • regularRes b.pt j (t i)) := by
    have hu : Function.Bijective (fun a : Γ(Y,W) => a • regularRes T j (s 0)) := by
      have e (c : Fin 1 → Γ(Y,W)) :
          frameMap Γ(Y,W) (fun i => regularRes T j (s i)) c =
            c 0 • regularRes T j (s 0) :=
        Fin.sum_univ_one (fun i => c i • regularRes T j (s i))
      constructor
      · intro a d h
        have h' := (hs W j).1 ((e (fun _ => a)).trans (h.trans (e (fun _ => d)).symm))
        exact congrFun h' 0
      · intro z
        obtain ⟨c,hc⟩ := (hs W j).2 z
        exact ⟨c 0, (e c).symm.trans hc⟩
    have he (i : I) :
        regularRes b.pt j (t i) = (b.ι i).app W (regularRes T j (s 0)) :=
      (OpenCech.app_res (b.ι i) j (s 0)).symm
    simp only [he]
    exact lineCopies_coordinates hb W _ hu
  refine ⟨U, hx, I, ⟨Fintype.equivFin I⟩, ?_⟩
  suffices Nonempty ((b.pt : _root_.SheafOfModules.{0} Y.ringCatSheaf).over U ≅
      _root_.SheafOfModules.free (R := Y.ringCatSheaf.over U) I) from ⟨this.some.symm⟩
  apply Stacks.SheafOfModules.nonempty_over_iso_free_of_inj_of_surj b.pt (U := U) t
  · intro W j
    exact (bij W j.le).1
  · intro W j z y hy
    obtain ⟨c,hc⟩ := (bij W j.le).2 z
    exact ⟨W,𝟙 W,hy,c,(Stacks.SheafOfModules.res_id b.pt z).trans hc.symm⟩

end Copies

theorem bundle_dual_sequence {F M : Y.Modules} {k m : ℕ}
    (hF : BundleRank F k) (hM : BundleRank M m)
    (p : M ⟶ dualSheaf F) (hp : Epi p) (e : IsIso (toDoubleDual F)) :
    ∃ (Z : Y.Modules) (i : F ⟶ dualSheaf M) (g : dualSheaf M ⟶ Z) (w : i ≫ g = 0),
      (ShortComplex.mk i g w).ShortExact ∧ BundleRank Z (m - k) := by
  letI : Epi p := hp
  letI : IsIso (toDoubleDual F) := e
  letI hd := isFiniteLocallyFreeOfRank_dualSheaf F k hF
  letI hk := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi
    p hp m k hM hd
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} M m := hM
  obtain ⟨w,hs⟩ := exists_dualSheaf_shortExact (kernel.ι p) p (kernel.condition p)
    inferInstance hp (ShortComplex.exact_kernel p)
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (kernel p) (m-k))
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree M m)
    (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (dualSheaf F) k)
  have w' : (toDoubleDual F ≫ dualMap p) ≫ dualMap (kernel.ι p) = 0 := by
    rw [Category.assoc, w, comp_zero]
  let a : ShortComplex.mk (toDoubleDual F ≫ dualMap p) (dualMap (kernel.ι p)) w' ≅
      ShortComplex.mk (dualMap p) (dualMap (kernel.ι p)) w :=
    ShortComplex.isoMk (asIso (toDoubleDual F)) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
  exact ⟨_,_,_,w',ShortComplex.shortExact_of_iso a.symm hs,
    isFiniteLocallyFreeOfRank_dualSheaf _ _ hk⟩

theorem finiteSummand_iso {C : Type*} [Category* C] [Preadditive C] {A B T : C}
    (e : A ≅ B) (h : FiniteSummand T B) : FiniteSummand T A := by
  obtain ⟨n,p,i,h⟩ := h
  refine ⟨n, fun j => e.hom ≫ p j, fun j => i j ≫ e.inv, ?_⟩
  simp only [Category.assoc, ← Preadditive.comp_sum]
  rw [← Preadditive.sum_comp' Finset.univ p i e.inv, h, Category.id_comp, Iso.hom_inv_id]

theorem dualCopies_summand (L : Y.Modules) [IsInvertibleModule Y L] (d : ℕ)
    {I : Type} [Finite I] {b : Bicone (fun _ : I => tensorPowModule Y L (-(d : ℤ)))}
    (hb : b.IsBilimit) :
    FiniteSummand (tensorPowModule Y L (d : ℤ)) (dualSheaf b.pt) := by
  classical
  letI := Fintype.ofFinite I
  let T := tensorPowModule Y L (d : ℤ)
  letI : HasBiproduct (fun _ : I => T) := HasBiproduct.of_hasProduct _
  let H : Y.Modules ⥤ (Y.Modules)ᵒᵖ :=
    Stacks.SheafOfModules.InternalHom.sheafInternalHomFunctor
      (Opens.grothendieckTopology Y) Y.sheaf (SurfaceRR.unit Y)
  letI : PreservesColimitsOfShape (Discrete I) H :=
    Stacks.SheafOfModules.InternalHom.sheafInternalHomFunctor_preservesColimitsOfShape
      (Opens.grothendieckTopology Y) Y.sheaf (SurfaceRR.unit Y) (Discrete I)
  let a : dualSheaf b.pt ≅ biproduct (fun _ : I => T) :=
    dual_sum_iso H (I := I) (U := tensorPowModule Y L (-(d : ℤ))) (T := T) (b := b)
      hb (dual_negative_power L d)
  exact finiteSummand_iso a (finiteSummand_copies T I)

/-- Both auxiliary terms are bundles of fixed ranks. No connectedness
assumption, positive-rank assumption or lower bound on the number of
generators enters the construction. -/
theorem high_bundle_sequences (r : Y ⟶ complexSpec) [IsProper r]
    (L : Y.Modules) [IsInvertibleModule Y L] (hL : Stacks.Ample.IsAmple Y L)
    (F : Y.Modules) (k : ℕ) (hF : BundleRank F k) (N : ℕ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ (M Z : Y.Modules) (i : F ⟶ M) (g : M ⟶ Z) (w : i ≫ g = 0),
      (ShortComplex.mk i g w).ShortExact ∧ (∃ m, BundleRank M m) ∧
        (∃ t, BundleRank Z t) ∧ FiniteSummand (tensorPowModule Y L (d : ℤ)) M := by
  classical
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F k := hF
  letI : IsLocallyNoetherian complexSpec := AlgebraicGeometry.isLocallyNoetherian_Spec.mpr inferInstance
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian r
  have c := SurfaceRR.coherent r F k
  have c' := Stacks.AlgebraicGeometry.InternalHomLocalKernel.isCoherent_dualSheaf F c
  obtain ⟨a,ha⟩ := high_power_presentations L hL (dualSheaf F) c'
  let d := max N a
  obtain ⟨I,hI,b,hb,p,hp⟩ := ha d (le_max_right _ _)
  letI : Finite I := hI
  letI := Fintype.ofFinite I
  have ht := Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_one_of_isInvertible
    (tensorPowModule Y L (-(d : ℤ))) (isInvertibleModule_tensorPowModule Y L _)
  have hm := lineCopies_rank (b := b) hb ht
  obtain ⟨Z,i,g,w,hs,hz⟩ := bundle_dual_sequence hF hm p hp (bundle_bidual_iso F k hF c c')
  exact ⟨d, le_max_left _ _, dualSheaf b.pt, Z, i, g, w, hs,
    ⟨_, isFiniteLocallyFreeOfRank_dualSheaf _ _ hm⟩, ⟨_,hz⟩,
    dualCopies_summand L d (b := b) hb⟩

end QHD.StacksBridge.Analytification
