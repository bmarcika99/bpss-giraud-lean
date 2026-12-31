import QHD.StacksBridge.AnalyticLowerEmbedding
import StacksFrontier.AlgebraicGeometry.AmpleFiniteAffineNonvanishing.Basic
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic

/-! # Three sections of a common polarization on the complex surface

Take one affine nonvanishing open missing a specified point. The second
meets every component of its complement. The third contains the finite
set missed by the first two. Taking powers preserves all three opens.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.Ample

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

section Dimension

open Order Set
open TopologicalSpace.IrreducibleCloseds (closureSingleton)

variable {Z : Type} [TopologicalSpace Z]

theorem proper_surface_open (hd : topologicalKrullDim Z = ((2 : ℕ) : WithBot ℕ∞)) :
    ∃ (W : Opens Z) (u v : Z), u ∈ W ∧ v ∉ W := by
  have h : 1 ≤ krullDim (IrreducibleCloseds Z) :=
    (show (1 : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) by decide).trans hd.ge
  obtain ⟨A,B,hAB⟩ := one_le_krullDim_iff.mp h
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬ (B : Set Z) ⊆ A from hAB.not_ge)
  obtain ⟨y,hy⟩ := A.isIrreducible.nonempty
  exact ⟨⟨(A : Set Z)ᶜ,A.isClosed.isOpen_compl⟩,x,y,hx',fun h => h hy⟩

variable [T0Space Z] [QuasiSober Z] [NoetherianSpace Z] [IrreducibleSpace Z]

/-- Meeting one point on each irreducible piece of the first cut suffices.
A nontrivial specialization on the second cut would give a chain of length three. -/
theorem finite_second_cut (hd : topologicalKrullDim Z = ((2 : ℕ) : WithBot ℕ∞))
    (U : Opens Z) (u : Z) (hu : u ∈ U) :
    ∃ E : Set Z, E.Finite ∧ ∀ V : Opens Z, E ⊆ (V : Set Z) →
      ((U : Set Z)ᶜ ∩ (V : Set Z)ᶜ).Finite := by
  classical
  obtain ⟨S,hS,hcl,hi,hcover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible U.isOpen.isClosed_compl
  let pick (A : S) : Z := (hi A.val A.property).nonempty.choose
  have se : (Set.univ : Set S).Finite := by
    letI := hS.fintype
    exact Set.finite_univ
  refine ⟨Set.range pick, by simpa only [Set.image_univ] using se.image pick, ?_⟩
  intro V hV
  obtain ⟨T,hT,hcl',hi',hcov⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (U.isOpen.isClosed_compl.inter V.isOpen.isClosed_compl)
  rw [hcov]
  refine hT.sUnion fun D hD => ?_
  obtain ⟨x,hx⟩ := QuasiSober.sober (hi' D hD) (hcl' D hD)
  have sub : D ⊆ (U : Set Z)ᶜ ∩ (V : Set Z)ᶜ :=
    fun z hz => hcov.symm ▸ Set.mem_sUnion.mpr ⟨D,hD,hz⟩
  have hxS : x ∈ ⋃₀ S := hcover ▸ (sub hx.mem).1
  obtain ⟨A,hA,hxA⟩ := Set.mem_sUnion.mp hxS
  have hAU : A ⊆ (U : Set Z)ᶜ :=
    fun z hz => hcover.symm ▸ Set.mem_sUnion.mpr ⟨A,hA,hz⟩
  let C : IrreducibleCloseds Z := ⟨A,hi A hA,hcl A hA⟩
  let P : IrreducibleCloseds Z := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ Z,isClosed_univ⟩
  have hCP : C < P := by
    apply lt_of_le_not_ge
    · exact Set.subset_univ A
    · intro h
      exact hAU (h (show u ∈ P from trivial)) hu
  have hXC : closureSingleton x < C := by
    apply lt_of_le_not_ge
    · exact closure_minimal (Set.singleton_subset_iff.mpr hxA) (hcl A hA)
    intro h
    let a : S := ⟨A,hA⟩
    have ha : pick a ∈ A := (hi A hA).nonempty.choose_spec
    have hc : pick a ∈ closure ({x} : Set Z) := h ha
    rw [hx.def] at hc
    exact (sub hc).2 (hV ⟨a,rfl⟩)
  apply (Set.finite_singleton x).subset
  intro y hy
  have hym : y ∈ closure ({x} : Set Z) := hx.def.symm ▸ hy
  have hxy := specializes_iff_mem_closure.mpr hym
  have hle : closureSingleton y ≤ closureSingleton x := specializes_iff_closure_subset.mp hxy
  change y = x
  by_contra hne
  have hlt : closureSingleton y < closureSingleton x :=
    lt_of_le_not_ge hle fun h => hne ((specializes_iff_closure_subset.mpr h).antisymm hxy).eq
  have chain : ∃ l : LTSeries (IrreducibleCloseds Z), l.length = 3 :=
    ⟨(((RelSeries.singleton _ (closureSingleton y)).snoc (closureSingleton x)
      (by simpa using hlt)).snoc C (by simpa using hXC)).snoc P (by simpa using hCP),rfl⟩
  have he : ((3 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) :=
    (le_krullDim_iff.mpr chain).trans hd.le
  exact (by decide : ¬ ((3 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞)) he

end Dimension

section Geometry

open Stacks.GradedSections (powSections)
open Stacks.AmpleFiniteAvoidance (nvOpen coe_nvOpen)
open Stacks.SectionExtension (exists_affine_nvOpen_containing_finite_le_of_isAmple)

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {Y : Scheme.{0}} (L : Y.Modules) [IsInvertibleModule Y L]

theorem same_open_in_degree {d n : ℕ} (a : powSections L d) (hd : d ∣ n) (hn : 1 ≤ n) :
    ∃ s : Γ(tensorPowModule Y L (n : ℤ), ⊤),
      Stacks.AmpleTheory.powNonvanishingOpen Y L n s = nvOpen L a := by
  obtain ⟨b,hb⟩ := Stacks.AmpleAffineAvoidance.exists_pow_of_dvd L a hd hn
  obtain ⟨s,hs⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_tensorPow_powNonvanishingOpen_eq L b
  exact ⟨s,hs.trans (Opens.ext (by rw [coe_nvOpen,coe_nvOpen,hb]))⟩

def AffineTriple (A B C : Y.Opens) : Prop :=
  IsAffineOpen A ∧ IsAffineOpen B ∧ IsAffineOpen C ∧
  (∃ x : Y, x ∈ A) ∧ (∃ x : Y, x ∉ A ∧ x ∈ B) ∧
  ((A : Set Y)ᶜ ∩ (B : Set Y)ᶜ).Finite ∧ ∀ x : Y, x ∈ A ∨ x ∈ B ∨ x ∈ C

theorem three_affine_sections [IsNoetherian Y] [IrreducibleSpace Y]
    (hd : topologicalKrullDim Y = ((2 : ℕ) : WithBot ℕ∞)) (hL : Stacks.Ample.IsAmple Y L) :
    ∃ n : ℕ, 1 ≤ n ∧ Stacks.Ample.IsAmple Y (tensorPowModule Y L (n : ℤ)) ∧
      ∃ a b c : Γ(tensorPowModule Y L (n : ℤ), ⊤),
        AffineTriple (Stacks.AmpleTheory.powNonvanishingOpen Y L n a)
          (Stacks.AmpleTheory.powNonvanishingOpen Y L n b)
          (Stacks.AmpleTheory.powNonvanishingOpen Y L n c) := by
  obtain ⟨W,u,v,hu,hv⟩ := proper_surface_open hd
  obtain ⟨d,a,hd',ha,haw,haff⟩ := exists_affine_nvOpen_containing_finite_le_of_isAmple
    L hL (Set.finite_singleton u) W (Set.singleton_subset_iff.mpr hu)
  have hua : u ∈ nvOpen L a := ha (by simp)
  have hva : v ∉ nvOpen L a := fun h => hv (haw h)
  obtain ⟨E,hE,hcut⟩ := finite_second_cut hd (nvOpen L a) u hua
  obtain ⟨e,b,he,hb,_,hbff⟩ := exists_affine_nvOpen_containing_finite_le_of_isAmple
    L hL (hE.insert v) ⊤ (fun _ _ => trivial)
  have hvb : v ∈ nvOpen L b := hb (by simp)
  have hfin := hcut (nvOpen L b) (Set.Subset.trans (Set.subset_insert v E) hb)
  obtain ⟨f,c,hf,hc,_,hcff⟩ := exists_affine_nvOpen_containing_finite_le_of_isAmple
    L hL hfin ⊤ (fun _ _ => trivial)
  let n := (d * e) * f
  have hn : 1 ≤ n := Nat.mul_pos (Nat.mul_pos hd' he) hf
  obtain ⟨s,hs⟩ := same_open_in_degree L a
    (dvd_trans (dvd_mul_right d e) (dvd_mul_right (d * e) f)) hn
  obtain ⟨t,ht⟩ := same_open_in_degree L b
    (dvd_trans (dvd_mul_left e d) (dvd_mul_right (d * e) f)) hn
  obtain ⟨w,hw⟩ := same_open_in_degree L c (dvd_mul_left f (d * e)) hn
  refine ⟨n,hn,Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L n hn hL,
    s,t,w,?_⟩
  rw [hs,ht,hw]
  refine ⟨haff,hbff,hcff,⟨u,hua⟩,⟨v,hva,hvb⟩,hfin,?_⟩
  intro x
  by_cases hx : x ∈ nvOpen L a
  · exact Or.inl hx
  by_cases hy : x ∈ nvOpen L b
  · exact Or.inr (Or.inl hy)
  exact Or.inr (Or.inr (hc ⟨hx,hy⟩))

end Geometry

end QHD.StacksBridge.Analytification
