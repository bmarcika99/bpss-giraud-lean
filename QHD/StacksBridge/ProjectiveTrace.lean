import QHD.StacksBridge.TraceCover
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Preimage
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper

/-! # The projective morphism associated to the two global sections

Compare generation on an affine neighbourhood with the intrinsic
nonvanishing locus. The morphism is over the actual base of the
resolution, even if the auxiliary projective embedding was not.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.ProjectiveSpaceSections Stacks.ProjectiveCohomology
open Stacks.SheafOfModules.TensorStalkRingedSpace
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.CartierTrace
open QHD.Numerical
open Stacks.SheafOfModules

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {X : Scheme.{u}}
    {E : ι → X.IdealSheafData} {B : ICycle ι}

/-- A generator remains a generator on smaller affine patches. Compare
it there to a local section with nonzero residue. -/
theorem generating_eq_nonvanishing
    [Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf (LineIdeal E B)]
    (z : Γ(LineIdeal E B,⊤)) :
    generatingOpen (LineIdeal E B) z =
      nonvanishingChart (LineIdeal E B)
        (sectionsOfTop (X := X.toRingedSpace) (LineIdeal E B) z) := by
  let L := LineIdeal E B
  let s := sectionsOfTop (X := X.toRingedSpace) L z
  apply le_antisymm
  · intro x hx
    obtain ⟨U,hxU,gen⟩ := (mem_generatingOpen (F := L) z x).mp hx
    obtain ⟨W,hxW,t,ht⟩ := exists_notMem_maximalIdeal_smul_top_of_isInvertible
      (X := X.toRingedSpace) L x
    have h : x ∈ (U.val ⊓ W : X.Opens) := ⟨hxU,hxW⟩
    obtain ⟨V,hV,hxV,l⟩ := exists_isAffineOpen_mem_and_subset h
    let l' : V ≤ W := l.trans inf_le_right
    obtain ⟨c,hc⟩ := generates_smaller (U := U) (W := ⟨V,hV⟩) z gen
      (l.trans inf_le_left) (res L l' t)
    have e : grpGerm X.toRingedSpace L.val x W hxW t =
        ringGerm X.toRingedSpace x V hxV c •
          grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) z := by
      calc
        _ = grpGerm X.toRingedSpace L.val x V hxV (res L l' t) :=
          (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
            (homOfLE l') x hxV t).symm
        _ = grpGerm X.toRingedSpace L.val x V hxV (c • s.eval (op V)) :=
          congrArg (grpGerm X.toRingedSpace L.val x V hxV) hc
        _ = _ := by
          rw [stalkModule_germ_smul]
          exact congrArg (fun m => ringGerm X.toRingedSpace x V hxV c • m)
            (germ_eval_sectionsOfTop (X := X.toRingedSpace) L z V hxV)
    rw [e] at ht
    exact (mem_nonvanishingLocus_sectionsOfTop_iff (X := X.toRingedSpace) L z x).mpr
      ((smul_notMem_maximalIdeal_smul_top_iff _ _).mp ht).2
  · intro x hx
    change x ∈ nonvanishingChart L s at hx
    obtain ⟨V,hV,hxV,l⟩ := exists_isAffineOpen_mem_and_subset hx
    apply (mem_generatingOpen (F := L) z x).mpr
    refine ⟨⟨V,hV⟩,hxV,?_⟩
    intro t
    obtain ⟨c,hc⟩ := (bijective_smul_eval_of_le_nonvanishingOpen
      (X := X.toRingedSpace) L s V l).2 t
    exact ⟨c,hc.symm⟩

private theorem target_affine (S : Scheme.{u}) [IsAffine S] (k : Fin 2) :
    IsAffineOpen (projectiveSpaceOver.toIntegralAtUniverse 1 S ⁻¹ᵁ standardOpen.{u} 1 k) := by
  have ha : IsAffineOpen (standardOpen.{u} 1 k) := by
    let R := ULift.{u} ℤ
    change IsAffineOpen (Proj.basicOpen (polyGrading R 1) (MvPolynomial.X k))
    rw [← Proj.opensRange_awayι (polyGrading R 1) (MvPolynomial.X k)
      (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one R 1 k) Nat.one_pos]
    exact isAffineOpen_opensRange _
  letI : IsAffineHom (pullback.snd (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} 1))) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
      (inferInstance : IsAffineHom (terminal.from S))
  exact ha.preimage (projectiveSpaceOver.toIntegralAtUniverse 1 S)

/-- The two opens are inverse images of affine opens under a single
proper morphism. The target need not be identified with any model of
the exceptional lines. -/
theorem projective_pair {S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) [IsProper f]
    (inv : InvertibleLine (LineIdeal E B)) (z w : Γ(LineIdeal E B,⊤))
    (cover : generatingOpen (LineIdeal E B) z ⊔ generatingOpen (LineIdeal E B) w = ⊤) :
    ∃ (g : X ⟶ projectiveSpaceOver 1 S) (p : projectiveSpaceOver 1 S ⟶ S),
      g ≫ p = f ∧ IsProper g ∧
      ∃ U V : (projectiveSpaceOver 1 S).Opens, IsAffineOpen U ∧ IsAffineOpen V ∧
        g ⁻¹ᵁ U = generatingOpen (LineIdeal E B) z ∧
        g ⁻¹ᵁ V = generatingOpen (LineIdeal E B) w := by
  let L := LineIdeal E B
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L := inv
  let a : Fin 2 → L.sections := fun i =>
    if i = 0 then sectionsOfTop (X := X.toRingedSpace) L z
    else sectionsOfTop (X := X.toRingedSpace) L w
  have h₀ : nonvanishingChart L (a 0) = generatingOpen L z :=
    (generating_eq_nonvanishing (E := E) (B := B) z).symm
  have h₁ : nonvanishingChart L (a 1) = generatingOpen L w := by
    simp only [a,if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
    exact (generating_eq_nonvanishing (E := E) (B := B) w).symm
  have h : (⨆ i, nonvanishingChart L (a i)) = ⊤ := by
    apply top_le_iff.mp
    rw [← cover]
    exact sup_le (h₀.ge.trans (le_iSup (fun i => nonvanishingChart L (a i)) 0))
      (h₁.ge.trans (le_iSup (fun i => nonvanishingChart L (a i)) 1))
  let g := morphismOver (n := 1) L a h f
  let p := pullback.fst (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} 1))
  have eq : g ≫ p = f := morphismOver_fst L a h f
  letI : IsProper p := projectiveSpaceOver.isProper 1 S
  letI : IsProper (g ≫ p) := by rw [eq]; infer_instance
  refine ⟨g,p,eq,IsProper.of_comp g p,_,_,target_affine S 0,target_affine S 1,?_,?_⟩
  · exact (morphismOver_preimage_basicOpen L a h f 0).trans h₀
  · exact (morphismOver_preimage_basicOpen L a h f 1).trans h₁

end QHD.StacksBridge.OpenCech.CartierTrace
