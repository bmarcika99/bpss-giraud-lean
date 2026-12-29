import QHD.StacksBridge.SurfaceField
import QHD.StacksBridge.CompactComparison
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFibreEulerCharacteristicUnconditional
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.PointwiseOpenLocus
import StacksFrontier.AlgebraicGeometry.ModuleLimits.Invertible
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso

/-! # The two Euler equalities from one proper family

Stacks 0B9T applies to a finitely presented relatively flat module, even
when its special fibre is not locally free. Truncation uses Grothendieck
vanishing on each proper fibre. The two coefficient fields can differ.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

/-! The following comparison is the general (not invertible-only) proof from
AxiomMath/Stacks, StacksFrontier/AlgebraicGeometry/Perfect/InvertibleFibreEulerConstant.lean
(Apache-2.0). It uses the unconditional fibre Euler-characteristic module;
we do not need the additional rank-open or Picard-scheme imports of that file. -/
namespace AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

private theorem qhdEulerSumEqOfIsFlatOver {S F : Scheme.{u}} [PreconnectedSpace S]
    (p : F ⟶ S) [IsProper p] [LocallyOfFinitePresentation p]
    (H : F.Modules) (hH : H.IsFinitePresentation) (hflat : IsFlatOver p.toLRSHom.toShHom H)
    {K₁ K₂ : Type u} [Field K₁] [Field K₂]
    (x₁ : Spec (.of K₁) ⟶ S) (x₂ : Spec (.of K₂) ⟶ S)
    {Z₁ Z₂ : Scheme.{u}} (q₁ : Z₁ ⟶ F) (g₁ : Z₁ ⟶ Spec (.of K₁)) (sq₁ : IsPullback q₁ g₁ p x₁)
    (q₂ : Z₂ ⟶ F) (g₂ : Z₂ ⟶ Spec (.of K₂)) (sq₂ : IsPullback q₂ g₂ p x₂) :
    eulerSum K₁ g₁ ((Scheme.Modules.pullback q₁).obj H) =
      eulerSum K₂ g₂ ((Scheme.Modules.pullback q₂).obj H) := by
  have hfp : FinitePresentation p := FinitePresentation.mk inferInstance inferInstance inferInstance
  have h₁ := chiDerivedFibre_eq_eulerSum p hfp H hH hflat K₁ x₁ q₁ g₁ sq₁
    (IsLocalRing.closedPoint K₁)
  have h₂ := chiDerivedFibre_eq_eulerSum p hfp H hH hflat K₂ x₂ q₂ g₂ sq₂
    (IsLocalRing.closedPoint K₂)
  have hc := DerivedFibreBetti.isLocallyConstant_chiDerivedFibre S _
    (perfectDerivedPushforward_of_baseChange baseChangeDerivedPushforward p hfp inferInstance H hH
      hflat)
  rw [← h₁, ← h₂]
  exact hc.apply_eq_of_preconnectedSpace _ _

end AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

variable {K J : Type u} [Field K] [Field J] {X : Scheme.{u}}

theorem surfaceEuler_eq_eulerSum (p : X ⟶ Spec (.of K)) [IsProper p]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (G : X.Modules) :
    surfaceEuler p G = eulerSum K p G := by
  let a : ℕ → ℤ := fun n =>
    (-1 : ℤ) ^ n * (Module.finrank K (cohomologyOverField K p G n) : ℤ)
  have hs : Function.support a ⊆ (↑(Finset.range 3) : Set ℕ) := by
    intro n hn
    change n ∈ Finset.range 3
    rw [Finset.mem_range]
    by_contra h
    have hz := isZero_cohomologyOverField_of_topologicalKrullDim_le K p G
      (d := 2) (i := n) hd (by omega)
    letI : Subsingleton (cohomologyOverField K p G n) := ModuleCat.subsingleton_of_isZero hz
    have hzero : Module.finrank K (cohomologyOverField K p G n) = 0 :=
      Module.finrank_zero_of_subsingleton
    exact hn (by simp [a,hzero])
  have rank (n : ℕ) :
      Module.finrank K (cohomologyOverField K p G n) = hDim (RingHom.id K) p n G :=
    (overFieldIso p G n).toLinearEquiv.finrank_eq
  change surfaceEuler p G = ∑ᶠ n, a n
  rw [finsum_eq_sum_of_support_subset a hs]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,a,rank,surfaceEuler,fieldEuler] <;> ring

/-- Two actual fibres of a single family. In particular the same two
cartesian squares must work for functions and relative vector fields. -/
structure SurfaceFamily (Y : SurfaceData K) (W : SurfaceData J) where
  base : Scheme.{u}
  total : Scheme.{u}
  morphism : total ⟶ base
  connected : PreconnectedSpace base
  proper : IsProper morphism
  flat : Flat morphism
  presented : LocallyOfFinitePresentation morphism
  specialPoint : Spec (.of K) ⟶ base
  genericPoint : Spec (.of J) ⟶ base
  special : Y.scheme ⟶ total
  general : W.scheme ⟶ total
  specialSquare : IsPullback special Y.base morphism specialPoint
  genericSquare : IsPullback general W.base morphism genericPoint
  specialDim : topologicalKrullDim Y.scheme ≤ ((2 : ℕ) : WithBot ℕ∞)
  genericDim : topologicalKrullDim W.scheme ≤ ((2 : ℕ) : WithBot ℕ∞)

namespace SurfaceFamily

variable {Y : SurfaceData K} {W : SurfaceData J} (D : SurfaceFamily Y W)

include D in
theorem specialProper : IsProper Y.base :=
  MorphismProperty.of_isPullback (P := @IsProper) D.specialSquare D.proper

include D in
theorem genericProper : IsProper W.base :=
  MorphismProperty.of_isPullback (P := @IsProper) D.genericSquare D.proper

theorem equal_euler (G : D.total.Modules)
    (fp : G.IsFinitePresentation) (flat : IsFlatOver D.morphism.toLRSHom.toShHom G)
    {G₀ : Y.scheme.Modules} {Gη : W.scheme.Modules}
    (e₀ : (Scheme.Modules.pullback D.special).obj G ≅ G₀)
    (eη : (Scheme.Modules.pullback D.general).obj G ≅ Gη) :
    surfaceEuler Y.base G₀ = surfaceEuler W.base Gη := by
  letI := D.connected
  letI := D.proper
  letI := D.presented
  letI := D.specialProper
  letI := D.genericProper
  rw [surfaceEuler_eq_eulerSum Y.base D.specialDim,
    surfaceEuler_eq_eulerSum W.base D.genericDim,
    ← eulerSum_congr K Y.base e₀,← eulerSum_congr J W.base eη]
  exact AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.qhdEulerSumEqOfIsFlatOver
    D.morphism G fp flat
    D.specialPoint D.genericPoint D.special Y.base D.specialSquare D.general W.base D.genericSquare

include D in
theorem functions (e₀ : _root_.SheafOfModules.unit Y.scheme.ringCatSheaf ≅ Y.functions)
    (eη : _root_.SheafOfModules.unit W.scheme.ringCatSheaf ≅ W.functions) :
    W.chiO = Y.chiO := by
  letI := D.flat
  let G : D.total.Modules := _root_.SheafOfModules.unit D.total.ringCatSheaf
  let a : (Scheme.Modules.pullback D.special).obj G ≅
      _root_.SheafOfModules.unit Y.scheme.ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso D.special.toLRSHom.toShHom
  let b : (Scheme.Modules.pullback D.general).obj G ≅
      _root_.SheafOfModules.unit W.scheme.ringCatSheaf :=
    Stacks.PullbackAlgebra.pullbackUnitIso D.general.toLRSHom.toShHom
  exact (D.equal_euler G (Stacks.AlgebraicGeometry.ModuleLimits.isFinitePresentation_unit D.total)
    (fun x => (isFlatOverAt_unit_iff_isFlatAt D.morphism x).mpr
      (Flat.stalkMap D.morphism x)) (a ≪≫ e₀) (b ≪≫ eη)).symm

end SurfaceFamily
end QHD.StacksBridge

#print axioms QHD.StacksBridge.surfaceEuler_eq_eulerSum
#print axioms QHD.StacksBridge.SurfaceFamily.equal_euler
#print axioms QHD.StacksBridge.SurfaceFamily.functions
