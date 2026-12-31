import QHD.StacksBridge.LerayFromSpectralSequence
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.Basic
import StacksFrontier.Algebra.Homology.DerivedCategory.GrothendieckSpectralSequenceFunctorial.FirstQuadrantAbutment

/-! # The Leray edge of an actual proper surface modification

The global term is the composite of module pushforward and global
sections. The closed-immersion library lemma used here for acyclicity
of pushforwards of injectives holds for every morphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions Stacks.Cohomology.Grothendieck
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

abbrev sections (Y : Scheme.{u}) : Y.Modules ⥤ ModuleCat.{u} Γ(Y,⊤) :=
  Stacks.Cohomology.AffineBase.moduleGlobalSections Y

variable {K : Type u} [Field K] {Z Y : Scheme.{u}} (p : Y ⟶ Spec (.of K))

abbrev scalars : ModuleCat.{u} Γ(Y,⊤) ⥤ ModuleCat.{u} K :=
  ModuleCat.restrictScalars (baseRingHom K p)

def fieldIso (F : Y.Modules) (n : ℕ) :
    (scalars p).obj (((sections Y).rightDerived n).obj F) ≅ surfaceH p n F :=
  ModuleCat.restrictScalarsComp'App (RingHom.id K) (baseRingHom K p)
    (baseRingHom K p) rfl (((sections Y).rightDerived n).obj F)

variable (ρ : Z ⟶ Y)

abbrev higherImage (n : ℕ) (F : Z.Modules) : Y.Modules :=
  ((Scheme.Modules.pushforward ρ).rightDerived n).obj F

def derivedSectionsIso (n : ℕ) :
    (sections Z).rightDerived n ⋙ ModuleCat.restrictScalars ρ.appTop.hom ≅
      (Scheme.Modules.pushforward ρ ⋙ sections Y).rightDerived n := by
  let R := ModuleCat.restrictScalars.{u} ρ.appTop.hom
  letI : R.Additive := ⟨by intros; rfl⟩
  letI : PreservesFiniteLimits R := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  letI : PreservesFiniteColimits R := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  letI : R.PreservesHomology := Functor.preservesHomologyOfExact R
  exact Stacks.Cohomology.ModuleComparison.rightDerivedCompIso (sections Z) R
    (Scheme.Modules.pushforward ρ ⋙ sections Y)
    (Stacks.Cohomology.AffineBase.sectionsRestrictionIsoTop ρ) n

def totalIso (F : Z.Modules) (n : ℕ) :
    (scalars p).obj (((Scheme.Modules.pushforward ρ ⋙ sections Y).rightDerived n).obj F) ≅
      surfaceH (ρ ≫ p) n F := by
  have he : ρ.appTop.hom.comp (baseRingHom K p) = baseRingHom K (ρ ≫ p) := by
    change ρ.appTop.hom.comp ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom =
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (ρ ≫ p).appTop).hom
    rw [← CommRingCat.hom_comp,Scheme.Hom.comp_appTop,Category.assoc]
  exact (scalars p).mapIso ((derivedSectionsIso ρ n).app F).symm ≪≫
    (ModuleCat.restrictScalarsComp'App (baseRingHom K p) ρ.appTop.hom
      (baseRingHom K (ρ ≫ p)) he.symm (((sections Z).rightDerived n).obj F)).symm ≪≫
    fieldIso (ρ ≫ p) F n

/-- K-linear descent of the degree-zero row for the given sheaf.
The isomorphism identifying its pushforward is separate geometric input. -/
def rowIso {V : Y.Modules} {F : Z.Modules}
    (e : (Scheme.Modules.pushforward ρ).obj F ≅ V) (n : ℕ) :
    (scalars p).obj (((sections Y).rightDerived n).obj (higherImage ρ 0 F)) ≅ surfaceH p n V :=
  (scalars p).mapIso (((sections Y).rightDerived n).mapIso
    (((Scheme.Modules.pushforward ρ).rightDerivedZeroIsoSelf.app F) ≪≫ e)) ≪≫ fieldIso p V n

/-- Incorporate the ground field in the second functor. This gives
an abutment in K-modules, as required by the existing QHD edge
constructor, without a change of category on spectral sequences. -/
def surfaceEdgeWith {V : Y.Modules} {F : Z.Modules}
    (e : (Scheme.Modules.pushforward ρ).obj F ≅ V)
    {L : ModuleCat.{u} K} (l : surfaceH p 0 (higherImage ρ 1 F) ≅ L)
    (z02 : IsZero (surfaceH p 0 (higherImage ρ 2 F)))
    (z11 : IsZero (surfaceH p 1 (higherImage ρ 1 F))) :
    LerayEdge p (ρ ≫ p) V F L := by
  let A := Scheme.Modules.pushforward ρ
  let T := scalars p
  letI : T.Additive := ⟨by intros; rfl⟩
  letI : PreservesFiniteLimits T := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  letI : PreservesFiniteColimits T := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  letI : T.PreservesHomology := Functor.preservesHomologyOfExact T
  let G := sections Y ⋙ T
  let g (n : ℕ) : (sections Y).rightDerived n ⋙ T ≅ G.rightDerived n :=
    Stacks.Cohomology.ModuleComparison.rightDerivedCompIso (sections Y) T G (Iso.refl _) n
  let t (n : ℕ) : (A ⋙ sections Y).rightDerived n ⋙ T ≅ (A ⋙ G).rightDerived n :=
    Stacks.Cohomology.ModuleComparison.rightDerivedCompIso (A ⋙ sections Y) T (A ⋙ G)
      (Functor.associator A (sections Y) T) n
  have ac (I : Z.Modules) (hi : Injective I) : G.rightAcyclic (A.obj I) := by
    have h := Stacks.Cohomology.ClosedImmersion.rightAcyclic_moduleGlobalSections_pushforward_injective
      ρ I hi
    refine (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat G _).mpr ?_
    intro n hn
    have hz := (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat (sections Y) _).mp h n hn
    exact (T.map_isZero hz).of_iso ((g n).app (A.obj I)).symm
  let D := (natAbutment A G ac).toFirstQuadrantAbutment F
  let E := (derivedTruncationSpectralSequenceNatFunctor A G).obj F
  let b (i j : ℕ) : (E.page 2).X (i,j) ≅
      T.obj (((sections Y).rightDerived i).obj (higherImage ρ j F)) :=
    (natPageTwoIso A G i j).app F ≪≫ ((g i).app (higherImage ρ j F)).symm
  let row (i : ℕ) := b i 0 ≪≫ rowIso p ρ e i
  let total (i : ℕ) := ((t i).app F).symm ≪≫ totalIso p ρ F i
  exact LerayEdge.ofFirstQuadrantAbutment p (ρ ≫ p) D
    (row 0).toLinearEquiv (row 1).toLinearEquiv
    (b 0 1 ≪≫ fieldIso p (higherImage ρ 1 F) 0 ≪≫ l).toLinearEquiv
    (row 2).toLinearEquiv (total 0).toLinearEquiv (total 1).toLinearEquiv
    (total 2).toLinearEquiv
    (z02.of_iso (b 0 2 ≪≫ fieldIso p (higherImage ρ 2 F) 0))
    (z11.of_iso (b 1 1 ≪≫ fieldIso p (higherImage ρ 1 F) 1))

end QHD.StacksBridge.Leray
