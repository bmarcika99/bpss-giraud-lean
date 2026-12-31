import QHD.StacksBridge.HolomorphicModuleCohomology
import StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.SoftAcyclic
import StacksFrontier.Homology.DerivedIndexing.Basic
import Mathlib.Topology.Sheaves.LocallySurjective

/-! # Vanishing from a two-step resolution by soft abelian sheaves -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Stacks.Topology
open scoped Stacks.StandardDerivedModel

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

abbrev AbSheaf (V : TopCat.{0}) :=
  Sheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0}

variable {V : TopCat.{0}} {F A B C : AbSheaf V}

def LocallyExact (i : F ⟶ A) (d : A ⟶ B) : Prop :=
  ∀ (U : Opens V) (a : A.obj.obj (op U)), d.hom.app (op U) a = 0 →
    ∀ x ∈ U, ∃ (D : Opens V) (k : D ≤ U), x ∈ D ∧
      ∃ b : F.obj.obj (op D), i.hom.app (op D) b = A.obj.map (homOfLE k).op a

theorem mono_on_sections (i : F ⟶ A) [Mono i] (U : Opens V) :
    Function.Injective (i.hom.app (op U)) := by
  let L := sheafToPresheaf (Opens.grothendieckTopology V) AddCommGrpCat.{0} ⋙
    (evaluation (Opens V)ᵒᵖ AddCommGrpCat.{0}).obj (op U)
  exact (AddCommGrpCat.mono_iff_injective (L.map i)).mp (L.map_mono i)

theorem exact_of_local (i : F ⟶ A) (d : A ⟶ B) (w : i ≫ d = 0)
    (h : LocallyExact i d) : (ShortComplex.mk i d w).Exact := by
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  change Epi (kernel.lift d i w)
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (X := V) (C := AddCommGrpCat.{0})
    (kernel.lift d i w)).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hx
  let j := kernel.ι d
  let a := j.hom.app (op U) t
  have ha : d.hom.app (op U) a = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun f : kernel d ⟶ B => f.hom.app (op U))
      (kernel.condition d)) t
  obtain ⟨D,k,hxD,b,hb⟩ := h U a ha x hx
  refine ⟨D,k,⟨b,mono_on_sections j D ?_⟩,hxD⟩
  have hl : kernel.lift d i w ≫ j = i := kernel.lift_ι _ _ _
  exact (ConcreteCategory.congr_hom
    (congrArg (fun f : F ⟶ A => f.hom.app (op D)) hl) b).trans
      (hb.trans (ConcreteCategory.congr_hom (j.hom.naturality (homOfLE k).op) t).symm)

variable [CompactSpace V] [T2Space V]

theorem soft_higher (A : AbSheaf V) (ha : IsSoft A) (q : ℕ) (hq : 0 < q) :
    IsZero ((underlyingH V q).obj A) := by
  letI : EnoughInjectives (TopCat.Sheaf AddCommGrpCat.{0} V) :=
    inferInstanceAs (EnoughInjectives (AbSheaf V))
  have hac := rightAcyclic_sections_of_isSoft (Z := V) A ha
  exact (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat
    (sectionsFunctor V) A).mp hac q hq

theorem soft_shift (S : ShortComplex (AbSheaf V)) (hs : S.ShortExact)
    (ha : IsSoft S.X₂) (q : ℕ) (hz : IsZero ((underlyingH V q).obj S.X₃)) :
    IsZero ((underlyingH V (q+1)).obj S.X₁) := by
  let L := sectionsFunctor V
  let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  have hd : E.δ hs q = 0 := (show IsZero ((E.functor q).obj S.X₃) from hz).eq_of_src _ _
  haveI : Mono ((L.rightDerived (q+1)).map S.f) :=
    (ShortComplex.exact_iff_mono _ hd).mp (E.exact_δ₂ hs q)
  exact IsZero.of_mono ((L.rightDerived (q+1)).map S.f)
    (soft_higher S.X₂ ha (q+1) (Nat.succ_pos q))

/-- The two shifts use the actual kernel of the last arrow. Exactness
at the middle term is needed on germs only. -/
theorem vanish_of_soft_resolution (i : F ⟶ A) (d : A ⟶ B) (e : B ⟶ C)
    (hi : Mono i) (he : Epi e) (h₀ : i ≫ d = 0) (h₁ : d ≫ e = 0)
    (ex₀ : LocallyExact i d) (ex₁ : LocallyExact d e)
    (ha : IsSoft A) (hb : IsSoft B) (hc : IsSoft C) (q : ℕ) (hq : 2 < q) :
    IsZero ((underlyingH V q).obj F) := by
  let p := kernel.lift e d h₁
  have hp : p ≫ kernel.ι e = d := kernel.lift_ι _ _ _
  have ep : Epi p := (ShortComplex.exact_iff_epi_kernel_lift _).mp
    (exact_of_local d e h₁ ex₁)
  have w : i ≫ p = 0 := by
    apply (cancel_mono (kernel.ι e)).mp
    rw [Category.assoc, hp, h₀, zero_comp]
  have ex : LocallyExact i p := by
    intro U a h
    apply ex₀ U a
    have hh := ConcreteCategory.congr_hom
      (congrArg (fun f : A ⟶ B => f.hom.app (op U)) hp) a
    change (kernel.ι e).hom.app (op U) (p.hom.app (op U) a) = _ at hh
    rw [← hh, h, map_zero]
  have hleft : (ShortComplex.mk i p w).ShortExact :=
    { exact := exact_of_local i p w ex, mono_f := hi, epi_g := ep }
  have hright : (ShortComplex.kernelSequence e).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact e, epi_g := he }
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ q from hq)
  rw [hn, Nat.add_comm 3 n]
  exact soft_shift _ hleft ha (n+2)
    (soft_shift _ hright hb (n+1) (soft_higher C hc (n+1) (Nat.succ_pos n)))

end QHD.StacksBridge.HodgeComparison.Dolbeault
