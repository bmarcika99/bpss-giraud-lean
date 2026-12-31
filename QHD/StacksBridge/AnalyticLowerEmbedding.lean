import QHD.StacksBridge.AnalyticPowerVanishing
import StacksFrontier.AlgebraicGeometry.ReflexiveStalk.Basic
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-! # The algebraic embeddings for the comparison sequences

For an arbitrary finite locally free E, take finite generators of
Eᵛ(d), untwist, and dualize the resulting epimorphism. This gives
E ↪ (L^d)^{⊕r} for every sufficiently large d, with an acyclic target.
The construction is on the scheme side only.

The untwisting step follows Stacks.AmpleLocalGeneration, Tag 01Q3.
The stalk argument uses the finite free reflexivity proof from
AxiomMath/Stacks, with finite presentation supplied by coherence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open Stacks.Ample
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.SheafOfModules.SheafHomStalk
open Stacks.SheafOfModules.InternalHom (sheafInternalHomFunctor)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

section Dual

variable {C : Type*} [Category* C] [Abelian C]
  (H : C ⥤ Cᵒᵖ)

theorem mono_by_duality [PreservesColimitsOfShape WalkingParallelPair H]
    {M N : C} (p : M ⟶ N) [Epi p] : CategoryTheory.Mono (H.map p).unop := by
  have w : kernel.ι p ≫ p = (0 : kernel p ⟶ M) ≫ p := by simp
  haveI : Epi (ShortComplex.kernelSequence p).g := inferInstanceAs (Epi p)
  have hc : IsColimit (Cofork.ofπ p w) := (ShortComplex.kernelSequence_exact p).gIsCokernel
  haveI : Epi (H.map p) := epi_of_isColimit_cofork (isColimitCoforkMapOfIsColimit H w hc)
  infer_instance

/-- Turn a coproduct in the source into the prescribed biproduct in
the target, allowing an arbitrary model of the source biproduct. -/
def dual_sum_iso {I : Type} [Finite I] [PreservesColimitsOfShape (Discrete I) H]
    {U T : C} {b : Bicone (fun _ : I => U)} (hb : b.IsBilimit) (e : (H.obj U).unop ≅ T)
    [HasBiproduct (fun _ : I => T)] :
    (H.obj b.pt).unop ≅ biproduct (fun _ : I => T) := by
  classical
  letI := Fintype.ofFinite I
  letI : HasBiproduct (fun _ : I => U) := HasBiproduct.of_hasProduct _
  let a : b.pt ≅ ∐ (fun _ : I => U) :=
    biproduct.uniqueUpToIso _ hb ≪≫ biproduct.isoCoproduct _
  exact (H.mapIso a).unop.symm ≪≫
    (PreservesCoproduct.iso H (fun _ : I => U)).unop.symm ≪≫
    (opProductIsoCoproduct (fun _ : I => (H.obj U).unop)).unop ≪≫
    Pi.mapIso (fun _ : I => e) ≪≫
    (biproduct.isoProduct (fun _ : I => T)).symm

end Dual

variable {Y : Scheme.{0}} (L : Y.Modules) [IsInvertibleModule Y L]

def dual_negative_power (n : ℕ) :
    dualSheaf (tensorPowModule Y L (-(n : ℤ))) ≅ tensorPowModule Y L (n : ℤ) := by
  let A := tensorPowModule Y L (-(n : ℤ))
  let B := tensorPowModule Y L (n : ℤ)
  have hA : SurfaceRR.Line A :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry Y.presheaf Y.ringCatIsSheaf A).mpr
      (Stacks.Ample.isInvertibleModule_tensorPowModule Y L _)
  let e : SurfaceRR.tensor A B ≅ SurfaceRR.unit Y :=
    tensorPowModuleAddIso Y L (-(n : ℤ)) n ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr Y L (neg_add_cancel (n : ℤ)) ≪≫
      tensorPowModuleZeroIso Y L
  exact (Stacks.SheafOfModules.Invertible.tensorProductRightUnitor Y.presheaf
      Y.ringCatIsSheaf (dualSheaf A)).symm ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso Y (Iso.refl (dualSheaf A)) e.symm ≪≫
    (Stacks.SheafOfModules.Invertible.tensorProductAssociator Y.presheaf
      Y.ringCatIsSheaf (dualSheaf A) A B).symm ≪≫
    Stacks.RelativeVeryAmple.tensorModulesMapIso Y (SurfaceRR.evalIso A hA) (Iso.refl B) ≪≫
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Y.presheaf Y.ringCatIsSheaf B

section Generation

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
open CategoryTheory.MonoidalCategory

theorem high_power_presentations (hL : Stacks.Ample.IsAmple Y L)
    (F : Y.Modules) (hF : F.IsCoherent) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (I : Type) (_ : Finite I) (b : Bicone (fun _ : I => tensorPowModule Y L (-(n : ℤ))))
        (_ : b.IsBilimit) (p : b.pt ⟶ F), Epi p := by
  letI := hF
  obtain ⟨m, hm⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L hL F
    (_root_.isQuasicoherent_of_isCoherent F) _root_.SheafOfModules.IsCoherent.isFiniteType
  refine ⟨m.toNat, fun n hn => ?_⟩
  obtain ⟨σ, hσ⟩ := hm (n : ℤ) (by omega)
  letI : Finite σ.I := hσ
  obtain ⟨b,hb,p,hp,_⟩ := Stacks.AmpleGlobalGeneration.exists_epi_biproduct_of_epi_free L
    (n : ℤ) F ((F ⊗ tensorPowModule Y L (n : ℤ)).freeHomEquiv.symm σ.s) σ.epi
  exact ⟨σ.I, hσ, b, hb, p, hp⟩

end Generation

theorem bundle_bidual_iso (F : Y.Modules) (n : ℕ)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (c : F.IsCoherent) (d : (dualSheaf F).IsCoherent) :
    IsIso (toDoubleDual F) := by
  letI := hF
  letI := AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F n
  letI := c
  letI := d
  letI : F.IsFinitePresentation := isFinitePresentation_of_isCoherent F
  letI : (dualSheaf F).IsFinitePresentation := isFinitePresentation_of_isCoherent (dualSheaf F)
  refine isReflexive_of_forall_modStalk F ?_
  intro x
  obtain ⟨h₁,h₂⟩ := Stacks.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree F x
  letI : Module.Free (ringStalk Y.sheaf x) (modStalk F x) := h₁
  letI : Module.Finite (ringStalk Y.sheaf x) (modStalk F x) := h₂
  infer_instance

theorem embed_in_power_sum {F : Y.Modules} {n : ℕ} {I : Type} [Finite I]
    {b : Bicone (fun _ : I => tensorPowModule Y L (-(n : ℤ)))}
    (hb : b.IsBilimit) (p : b.pt ⟶ dualSheaf F) (hp : Epi p) (e : IsIso (toDoubleDual F)) :
    ∃ (M : Y.Modules) (i : F ⟶ M), CategoryTheory.Mono i ∧
      FiniteSummand (tensorPowModule Y L (n : ℤ)) M := by
  classical
  letI := Fintype.ofFinite I
  let T := tensorPowModule Y L (n : ℤ)
  letI : HasBiproduct (fun _ : I => T) := HasBiproduct.of_hasProduct _
  let H : Y.Modules ⥤ (Y.Modules)ᵒᵖ :=
    sheafInternalHomFunctor (Opens.grothendieckTopology Y) Y.sheaf (SurfaceRR.unit Y)
  letI : PreservesColimitsOfShape WalkingParallelPair H :=
    Stacks.SheafOfModules.InternalHom.sheafInternalHomFunctor_preservesColimitsOfShape
      (Opens.grothendieckTopology Y) Y.sheaf (SurfaceRR.unit Y) WalkingParallelPair
  letI : PreservesColimitsOfShape (Discrete I) H :=
    Stacks.SheafOfModules.InternalHom.sheafInternalHomFunctor_preservesColimitsOfShape
      (Opens.grothendieckTopology Y) Y.sheaf (SurfaceRR.unit Y) (Discrete I)
  letI : Epi p := hp
  letI : IsIso (toDoubleDual F) := e
  let a : (H.obj b.pt).unop ≅ biproduct (fun _ : I => T) :=
    dual_sum_iso H (I := I) (U := tensorPowModule Y L (-(n : ℤ))) (T := T) (b := b)
      hb (dual_negative_power L n)
  let j : dualSheaf (dualSheaf F) ⟶ (H.obj b.pt).unop := (H.map p).unop
  letI : CategoryTheory.Mono j := mono_by_duality H p
  exact ⟨_, toDoubleDual F ≫ j ≫ a.hom, inferInstance, finiteSummand_copies T I⟩

/-- All sufficiently high powers admit an embedding, so a bound obtained
independently on the analytic side can be imposed later. -/
theorem algebraic_acyclic_embeddings (r : Y ⟶ complexSpec) [IsProper r]
    (hL : Stacks.Ample.IsAmple Y L) (F : Y.Modules) (k : ℕ)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (M : Y.Modules) (i : F ⟶ M),
      CategoryTheory.Mono i ∧ FiniteSummand (tensorPowModule Y L (n : ℤ)) M ∧
      ∀ q : ℕ, 0 < q → IsZero (((ComparisonPair.sections Y.toRingedSpace).rightDerived q).obj M) := by
  letI := hF
  letI : IsLocallyNoetherian complexSpec := AlgebraicGeometry.isLocallyNoetherian_Spec.mpr inferInstance
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian r
  have c := SurfaceRR.coherent r F k
  have d := Stacks.AlgebraicGeometry.InternalHomLocalKernel.isCoherent_dualSheaf F c
  obtain ⟨a,ha⟩ := high_power_presentations L hL (dualSheaf F) d
  obtain ⟨b,hb⟩ := algebraic_powers_acyclic r L hL
  refine ⟨max a b, fun n hn => ?_⟩
  obtain ⟨I,hI,B,hB,p,hp⟩ := ha n ((le_max_left a b).trans hn)
  letI : Finite I := hI
  obtain ⟨M,i,hi,hm⟩ := embed_in_power_sum L (F := F) (n := n) (I := I) (b := B)
    hB p hp (bundle_bidual_iso F k hF c d)
  exact ⟨M, i, hi, hm, fun q hq =>
    finiteSummand_rightDerived_vanish (ComparisonPair.sections Y.toRingedSpace) q
      hm (hb n ((le_max_right a b).trans hn) q hq)⟩

def LowerEmbedding (F : Y.Modules) (n : ℕ) : Prop :=
  ∃ (M : Y.Modules) (i : F ⟶ M), CategoryTheory.Mono i ∧
    FiniteSummand (tensorPowModule Y L (n : ℤ)) M ∧
    ∀ q : ℕ, 0 < q → IsZero (((ComparisonPair.sections Y.toRingedSpace).rightDerived q).obj M)

open Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned Stacks.AmpleProjectiveImmersion

/-- A common polarization and a common bound for the three source modules.
This assertion is independent of the analytic vanishing problem. -/
theorem projective_column_lower_embeddings
    {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (hp : IsProjectiveMorphism p) :
    ∃ (A : (complexScheme p).Modules) (hA : IsInvertibleModule (complexScheme p) A),
      letI := hA
      Stacks.Ample.IsAmple (complexScheme p) A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        LowerEmbedding A (structureModule (complexScheme p)) n ∧
        LowerEmbedding A (complexProjection p).relativeDifferentials n ∧
        LowerEmbedding A (canonicalTwo (complexProjection p)) n := by
  let r := complexProjection p
  letI : IsProper r := isProper_of_isProjectiveMorphism _ (complex_projection_projective p hp)
  obtain ⟨m,j,hj,_⟩ := complex_projection_projective p hp
  letI : IsClosedImmersion j := hj
  let A := (Scheme.Modules.pullback (Noether.integralProjection j)).obj (twistingSheafAtUniverse m)
  letI hA : IsInvertibleModule (complexScheme p) A :=
    isInvertibleModule_pullback_twistingSheafAtUniverse (Noether.integralProjection j)
  have ha : Stacks.Ample.IsAmple (complexScheme p) A := Noether.embedding_ample j
  obtain ⟨a,ha₀⟩ := algebraic_acyclic_embeddings A r ha (structureModule (complexScheme p)) 1
    (SurfaceRR.line_rank (SurfaceRR.unit_line (complexScheme p)))
  obtain ⟨b,hb⟩ := algebraic_acyclic_embeddings A r ha r.relativeDifferentials 2
    (complex_cotangent_rank p eqd hd)
  obtain ⟨c,hc⟩ := algebraic_acyclic_embeddings A r ha (canonicalTwo r) 1
    (complex_volume_rank p eqd hd)
  exact ⟨A,hA,ha,max a (max b c),fun n hn =>
    ⟨ha₀ n (by omega), hb n (by omega), hc n (by omega)⟩⟩

end QHD.StacksBridge.Analytification
