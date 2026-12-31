import StacksFrontier.AlgebraicGeometry.CurveDegreeDeterminant
import StacksFrontier.AlgebraicGeometry.CurveDegreeInvariance.Unconditional
import StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Reduced
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Variety.Curve.ModificationCurve
import StacksFrontier.AlgebraicGeometry.Curves.NormalRegular
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.StalkSpread
import StacksFrontier.AlgebraicGeometry.TorsionQuasicoherent.Quotient
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.TorsionFreeDimensionOne
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.ConstantRank
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelConstantRank
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerShortExactIso
import StacksFrontier.AlgebraicGeometry.DeRham.ExteriorPowerPullback
import StacksFrontier.AlgebraicGeometry.AmplePowers.ModuleStalk

/-! # Degree of the determinant in rank two on an integral proper curve

Avoid the projective-bundle splitting tower in CurveDegreeDeterminantModification.
On the finite normalization a coherent extension of a generic line yields a
rank-one quotient after killing torsion. On a regular curve that quotient is
locally free, and its kernel is a line bundle. Degree invariance under the
normalization then gives the same statement on the original (possibly singular)
integral curve. No extra assumptions on the curve or the bundle are made.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.ModuleStalk
open Stacks.AlgebraicGeometry.StalkSpread
open Stacks.AlgebraicGeometry.TorsionQuasicoherent
open Stacks.AlgebraicGeometry.TorsionSubsheaf (torsionSubsheaf)
open Stacks.AlgebraicGeometry.ComponentDegrees

universe u

namespace QHD.StacksBridge.SurfaceRR.CurveDeterminant

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

attribute [local instance] Stacks.ModuleStalkSpecialization.stalkModule

variable {X : Scheme.{u}}

/-- The submodule of germs used by StalkSpread is the range of the actual
linear stalk map of the inclusion. -/
theorem submodule_stalk_finrank [IsIntegral X] {F : X.Modules} (G : F.Submodule)
    (P : Submodule (X.presheaf.stalk (genericPoint X))
      (F.presheaf.stalk (genericPoint X)))
    (hP : stalkSubmodule G (genericPoint X) = P) :
    let H : X.Modules := G.toSheafOfModules
    Module.finrank (X.presheaf.stalk (genericPoint X))
      (H.presheaf.stalk (genericPoint X)) =
    Module.finrank (X.presheaf.stalk (genericPoint X)) P := by
  let eta := genericPoint X
  let : Field (X.presheaf.stalk eta) := inferInstanceAs (Field X.functionField)
  let H : X.Modules := G.toSheafOfModules
  let j : H ⟶ F := G.ι
  let f : H.presheaf.stalk eta →ₗ[X.presheaf.stalk eta] F.presheaf.stalk eta :=
    { toFun := mapFun j eta
      map_add' := mapFun_add j eta
      map_smul' := mapFun_smul j eta }
  have hf : Function.Injective f :=
    TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      (f := j.mapPresheaf) (fun _ _ _ h => Subtype.val_injective h) eta
  have hr : LinearMap.range f = P := by
    rw [← hP]
    ext t
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨U, hx, s, rfl⟩ := H.presheaf.exists_germ_eq z
      refine ⟨U, hx, j.app U s, ?_, ?_⟩
      · exact s.property
      · exact (mapFun_germ j eta U hx s).symm
    · rintro ⟨U, hx, s, hs, rfl⟩
      let a : Γ(H, U) := ⟨s, hs⟩
      refine ⟨H.presheaf.germ U eta hx a, ?_⟩
      exact mapFun_germ j eta U hx a
  exact (LinearEquiv.ofInjective f hf).finrank_eq.trans (congrArg
    (fun P : Submodule (X.presheaf.stalk eta) (F.presheaf.stalk eta) =>
      Module.finrank (X.presheaf.stalk eta) P) hr)

/-- The torsion subsheaf has zero stalk at the generic point. -/
theorem torsion_generic_rank_zero [IsIntegral X] (F : X.Modules)
    [F.IsQuasicoherent] [(torsionModule F).IsCoherent] :
    Scheme.Modules.fiberRank (torsionModule F) (genericPoint X) = 0 := by
  let eta := genericPoint X
  let T := torsionModule F
  let j : T ⟶ F := torsionIncl F
  let : T.IsFiniteType := (inferInstance : T.IsCoherent).isFiniteType
  rw [Scheme.Modules.fiberRank_genericPoint_eq_finrank_stalk]
  let f := Stacks.ModuleStalk.map j eta
  have hj : Function.Injective f :=
    TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      (f := j.mapPresheaf) (fun _ _ _ h => Subtype.val_injective h) eta
  have hzero (z : T.presheaf.stalk eta) : z = 0 := by
    obtain ⟨U, hx, s, rfl⟩ := T.presheaf.exists_germ_eq z
    apply hj
    rw [map_zero]
    change mapFun j eta (T.presheaf.germ U eta hx s) = 0
    rw [mapFun_germ]
    obtain ⟨r, hr, hrs⟩ := isTorsionSection_val F s eta hx
    change r • (F.presheaf.germ U eta hx (j.app U s)) = 0 at hrs
    obtain ⟨a, ha⟩ := isUnit_of_ne_zero_stalk_genericPoint hr
    rw [← ha] at hrs
    calc
      _ = (↑a⁻¹ : X.presheaf.stalk eta) •
          ((a : X.presheaf.stalk eta) • F.presheaf.germ U eta hx (j.app U s)) := by
        rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      _ = 0 := by rw [hrs, smul_zero]
  let : Subsingleton (T.presheaf.stalk eta) := ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  exact Module.finrank_zero_of_subsingleton

/-- Every rank-two bundle on an integral regular curve has a line quotient.
The quotient is constructed, not assumed: spread a generic line to a coherent
submodule and divide the resulting quotient by its torsion. -/
theorem exists_line_quotient [IsIntegral X] [IsLocallyNoetherian X]
    (hreg : IsRegular X) (hd : topologicalKrullDim X ≤ 1) (E : X.Modules)
    [E.IsCoherent]
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2] :
    ∃ (L : X.Modules) (q : E ⟶ L), Epi q ∧
      AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} L 1 := by
  classical
  let eta := genericPoint X
  let : Field (X.presheaf.stalk eta) := inferInstanceAs (Field X.functionField)
  let : E.IsFiniteType := (inferInstance : E.IsCoherent).isFiniteType
  let := Scheme.Modules.finite_stalk_of_isCoherent E eta
  have hrE : Scheme.Modules.fiberRank E eta = 2 :=
    Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank E 2 eta
  have hrE' : Module.finrank (X.presheaf.stalk eta) (E.presheaf.stalk eta) = 2 :=
    (Scheme.Modules.fiberRank_genericPoint_eq_finrank_stalk E).symm.trans hrE
  let : Nontrivial (E.presheaf.stalk eta) :=
    Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank (X.presheaf.stalk eta) (E.presheaf.stalk eta))
  obtain ⟨v, hv⟩ := exists_ne (0 : E.presheaf.stalk eta)
  let P : Submodule (X.presheaf.stalk eta) (E.presheaf.stalk eta) :=
    Submodule.span _ {v}
  obtain ⟨G, hG, hP⟩ := exists_isCoherent_submodule_stalkSubmodule_eq_of_isLocallyNoetherian E eta P
  let H : X.Modules := G.toSheafOfModules
  let j : H ⟶ E := G.ι
  let : H.IsCoherent := hG
  have hj : Mono j := _root_.SheafOfModules.Submodule.instMonoι G
  let : Mono j := hj
  let : H.IsFiniteType := hG.isFiniteType
  have hrH : Scheme.Modules.fiberRank H eta = 1 := by
    rw [Scheme.Modules.fiberRank_genericPoint_eq_finrank_stalk H]
    exact (submodule_stalk_finrank G P hP).trans (finrank_span_singleton hv)
  let Q : X.Modules := cokernel j
  have hQc : Q.IsCoherent := AlgebraicGeometry.isCoherent_cokernel j
  let : Q.IsCoherent := hQc
  let : Q.IsQuasicoherent := isQuasicoherent_of_isCoherent Q
  have hqj : Epi (cokernel.π j) := inferInstance
  have hS : (ShortComplex.cokernelSequence j).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact j) hj hqj
  have hrQ : Scheme.Modules.fiberRank Q eta = 1 := by
    have h := @Scheme.Modules.fiberRank_genericPoint_add_of_shortExact X _
      (ShortComplex.cokernelSequence j) hS hG
      (show E.IsCoherent from inferInstance) hQc
    change Scheme.Modules.fiberRank E eta = Scheme.Modules.fiberRank H eta +
      Scheme.Modules.fiberRank Q eta at h
    omega
  let T : X.Modules := torsionModule Q
  let t : T ⟶ Q := torsionIncl Q
  have htmono : Mono t := _root_.SheafOfModules.Submodule.instMonoι (torsionSubsheaf Q)
  let : Mono t := htmono
  have hTc : T.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono X _ Q T
      hQc (by
        have hqc : (torsionSubsheaf Q).toSheafOfModules.IsQuasicoherent :=
          torsionSubsheaf_isQuasicoherent Q
        exact hqc) t htmono
  let : T.IsCoherent := hTc
  let L : X.Modules := torsionQuotient Q
  have hLc : L.IsCoherent := AlgebraicGeometry.isCoherent_cokernel t
  let : L.IsCoherent := hLc
  let : L.IsQuasicoherent := isQuasicoherent_of_isCoherent L
  have hqt : Epi (cokernel.π t) := inferInstance
  have hSL : (ShortComplex.cokernelSequence t).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact t) htmono hqt
  have hrL : Scheme.Modules.fiberRank L eta = 1 := by
    have h := @Scheme.Modules.fiberRank_genericPoint_add_of_shortExact X _
      (ShortComplex.cokernelSequence t) hSL hTc hQc hLc
    change Scheme.Modules.fiberRank Q eta = Scheme.Modules.fiberRank T eta +
      Scheme.Modules.fiberRank L eta at h
    have ht := torsion_generic_rank_zero Q
    change Scheme.Modules.fiberRank T eta = 0 at ht
    omega
  let : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u}
      (R := X.ringCatSheaf) L :=
    (AlgebraicGeometry.isTorsionFree_iff_isFiniteLocallyFree hreg hd L).mp
      (isTorsionFree_torsionQuotient Q)
  exact ⟨L, cokernel.π j ≫ cokernel.π t, CategoryTheory.epi_comp' hqj hqt,
    Scheme.Modules.isFiniteLocallyFreeOfRank_of_fiberRank_eq L 1 eta hrL⟩

variable {K : Type u} [Field K]

/-- On the regular normalization we only need the determinant identity for a
short exact sequence of two line bundles. -/
theorem degree_det_regular (p : X ⟶ Spec (.of K)) [IsProper p] [IsCurve K p]
    (hreg : IsRegular X) (hd : topologicalKrullDim X ≤ 1) (E : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2] :
    curveDegree K p hd E 2 =
      @curveDegree K _ X p _ hd (Scheme.Modules.exteriorPower E 2) 1
        (Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2) := by
  let : IsIntegral X := (‹IsCurve K p›).toIsVariety.toIsIntegral
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : E.IsCoherent :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank K p E 2
  obtain ⟨L, q, hq, hL⟩ := exists_line_quotient hreg hd E
  let : Epi q := hq
  let := hL
  let : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L :=
    Stacks.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one X L hL
  let F : X.Modules := kernel q
  have hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F 1 :=
    Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible_pred
      q hq inferInstance 1 inferInstance
  let : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F 1 := hF
  let S : ShortComplex X.Modules := ShortComplex.kernelSequence q
  have hS : S.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact q)
      (inferInstanceAs (Mono (kernel.ι q))) hq
  let := @Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self X F 1 hF
  let := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self L 1
  let := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2
  let A := Scheme.Modules.exteriorPower F 1
  let B := Scheme.Modules.exteriorPower L 1
  let C := ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj A).obj B
  let : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} C 1 :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X A B 1 1
  let e : C ≅ Scheme.Modules.exteriorPower E 2 :=
    @asIso _ _ _ _ _ (@Stacks.SheafOfModules.TopWedge.isIso_detComparison _ X.sheaf
      F E L (_root_.SheafOfModules.algebras _ F)
      (_root_.SheafOfModules.algebras _ E) (_root_.SheafOfModules.algebras _ L)
      (kernel.ι q) q (kernel.condition q) hS.exact hS.mono_f hS.epi_g 1 0 hF hL)
  have hadd := @curveDegree_add_of_shortExact_of_isProper K _ X p _ hd S hS 1 2 1
    hF (show AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2 from inferInstance) hL
  change curveDegree K p hd E 2 = curveDegree K p hd F 1 + curveDegree K p hd L 1 at hadd
  rw [hadd, @curveDegree_exteriorPower_one_eq K _ X p _ hd F hF,
    curveDegree_exteriorPower_one_eq K p hd L,
    ← curveDegree_eq_of_iso K p hd 1 e,
    curveDegree_tensorSheaf_eq_add K p hd A B 1 1] <;>
    simp only [Nat.cast_one, one_mul, A, B]

/-- The degree of the rank-two determinant on any integral proper curve.
Only the finite normalization, not a projective-bundle splitting tower, is used. -/
theorem degree_det (p : X ⟶ Spec (.of K)) [IsProper p] [IsCurve K p]
    (hd : topologicalKrullDim X ≤ 1) (E : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2] :
    curveDegree K p hd E 2 =
      @curveDegree K _ X p _ hd (Scheme.Modules.exteriorPower E 2) 1
        (Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2) := by
  let : IsIntegral X := (‹IsCurve K p›).toIsVariety.toIsIntegral
  let Y := normalizationSchemeOverField K p
  let g : Y ⟶ X := normalizationOverField K p
  let : IsFinite g := isFinite_normalizationOverField K p
  let : IsProper g := inferInstance
  let : IsProper (g ≫ p) := isProper_normalizationOverField_comp K p
  let : IsVariety K p := (‹IsCurve K p›).toIsVariety
  let : IsVariety K (g ≫ p) := isVariety_normalizationOverField K p
  let : IsIntegral Y := (‹IsVariety K (g ≫ p)›).toIsIntegral
  have hb : IsBirational g := Scheme.isBirational_normalization X
    (finite_irreducibleComponents_of_locallyOfFiniteType K p)
  have hm : IsModification g := ⟨hb, inferInstance, inferInstance⟩
  let : IsCurve K (g ≫ p) := isCurve_comp_of_isModification K p g hm
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (g ≫ p)
  let : IsNormal Y := Scheme.isNormal_normalizationScheme X
    (finite_irreducibleComponents_of_locallyOfFiniteType K p)
  have hdY : topologicalKrullDim Y ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (g ≫ p)).le
  have hreg : IsRegular Y := isRegular_of_isNormal_of_topologicalKrullDim_le_one Y hdY
  have hdX : topologicalKrullDim X = 1 := IsCurve.topologicalKrullDim_eq_one p
  have hbij : Set.BijOn g (genericPointsOne Y) (genericPointsOne X) := by
    rw [genericPointsOne_eq_singleton Y (IsCurve.topologicalKrullDim_eq_one (g ≫ p)),
      genericPointsOne_eq_singleton X hdX]
    have h := hb.bijOn
    rwa [genericPoints_eq_singleton, genericPoints_eq_singleton] at h
  have hstalk : ∀ z ∈ genericPointsOne Y, IsIso (g.stalkMap z) := by
    intro z hz
    rw [genericPointsOne_eq_singleton Y (IsCurve.topologicalKrullDim_eq_one (g ≫ p)),
      Set.mem_singleton_iff] at hz
    subst z
    exact IsBirational.isIso_stalkMap hb _ (by rw [genericPoints_eq_singleton]; rfl)
  let := isFiniteLocallyFreeOfRank_pullback g E 2
  let := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2
  let := Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self ((Scheme.Modules.pullback g).obj E) 2
  let := isFiniteLocallyFreeOfRank_pullback g (Scheme.Modules.exteriorPower E 2) 1
  rw [← curveDegree_pullback_eq_of_bijOn_genericPointsOne_of_isProper K (g ≫ p) p hdY hd g
      rfl hbij E 2 hstalk,
    ← curveDegree_pullback_eq_of_bijOn_genericPointsOne_of_isProper K (g ≫ p) p hdY hd g
      rfl hbij (Scheme.Modules.exteriorPower E 2) 1 hstalk,
    degree_det_regular (g ≫ p) hreg hdY _]
  exact curveDegree_eq_of_iso K (g ≫ p) hdY 1
    (Scheme.Modules.exteriorPowerPullbackIso g E (2 : ℤ)).symm

end QHD.StacksBridge.SurfaceRR.CurveDeterminant
