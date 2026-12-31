import QHD.StacksBridge.KoszulPresheaf
import QHD.StacksBridge.KoszulFrames
import QHD.StacksBridge.KoszulGerms
import QHD.StacksBridge.NoetherSymmetric
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCoherence

/-! # The short exact sequences of a rank-two bundle

Sheafify the homogeneous Koszul complex, then use the tensor comparison
and the identifications of exterior degrees 0, 1 and 2. In particular
the symmetric powers here are those of the symmetric algebra of E.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 450000

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

theorem transport_short_exact {C : Type*} [Category C] [Abelian C]
    {A B D A' B' D' : C} (i : A ≅ A') (j : B ≅ B') (k : D ≅ D')
    (f : A' ⟶ B') (g : B' ⟶ D') (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).ShortExact) :
    ∃ hw : (i.hom ≫ f ≫ j.inv) ≫ (j.hom ≫ g ≫ k.inv) = 0,
      (ShortComplex.mk (i.hom ≫ f ≫ j.inv) (j.hom ≫ g ≫ k.inv) hw).ShortExact := by
  have hw : (i.hom ≫ f ≫ j.inv) ≫ (j.hom ≫ g ≫ k.inv) = 0 := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc f g, w, zero_comp, comp_zero]
  let e : ShortComplex.mk (i.hom ≫ f ≫ j.inv) (j.hom ≫ g ≫ k.inv) hw ≅
      ShortComplex.mk f g w := ShortComplex.isoMk i j k (by simp) (by simp)
  exact ⟨hw, ShortComplex.shortExact_of_iso e.symm h⟩

variable {X : Scheme.{u}} (E : X.Modules)

abbrev attachSections (X : Scheme.{u}) :=
  PresheafOfModules.moduleSheafification.{u,u,u,u} (_root_.Opens.grothendieckTopology X)
    (Osharp := X.sheaf) (𝟙 X.sheaf.obj)

def symLowIso (n : ℕ) (hn : n ≤ 1) :
    sym E n ≅ (powerAlgebras E).tensor.piece (n : ℤ) :=
  _root_.SheafOfModules.symmetricPowerSheafifyIso _ (powerAlgebras E) n ≪≫
    (attachSections X).mapIso (lowIso (rawSections E) n hn).symm ≪≫
    (_root_.SheafOfModules.tensorPieceSheafifyIso _ (powerAlgebras E) n).symm

def symZeroIso : sym E 0 ≅ unit X :=
  symLowIso E 0 (by decide) ≪≫ (powerAlgebras E).tensorPieceZeroIsoUnit

def symOneIso : sym E 1 ≅ E :=
  symLowIso E 1 le_rfl ≪≫ (powerAlgebras E).tensorPieceIso 1

/-- Swap the factors to put the exterior power first in the Koszul complex. -/
def termIso (p q : ℕ) :
    tensor (sym E q) ((powerAlgebras E).exteriorPower p) ≅
      (attachSections X).obj (rawTerm (rawSections E) p q) :=
  Stacks.SheafOfModules.tensorSheafBraiding X.presheaf X.ringCatIsSheaf
      (sym E q) ((powerAlgebras E).exteriorPower p) ≪≫
    Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (X := X)
      (_root_.SheafOfModules.exteriorPowerSheafifyIso _ (powerAlgebras E) p)
      (_root_.SheafOfModules.symmetricPowerSheafifyIso _ (powerAlgebras E) q) ≪≫
    (PresheafOfModules.sheafificationTensorIso.{u,u,u,u,u} (_root_.Opens.grothendieckTopology X)
      (Osharp := X.sheaf) (𝟙 X.sheaf.obj)).app
      (PresheafOfModules.extPow p (rawSections E), PresheafOfModules.symPow q (rawSections E))

def middleIso (q : ℕ) :
    tensor (sym E q) E ≅ (attachSections X).obj (rawTerm (rawSections E) 1 q) :=
  Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (X := X) (Iso.refl (sym E q))
    (Scheme.Modules.exteriorPowerOneIsoSelf E).symm ≪≫ termIso E 1 q

def lastIso (q : ℕ) :
    sym E q ≅ (attachSections X).obj (rawTerm (rawSections E) 0 q) :=
  (Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
    X.ringCatIsSheaf (sym E q)).symm ≪≫
    Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (X := X) (Iso.refl (sym E q))
      (powerAlgebras E).exteriorPieceZeroIsoUnit.symm ≪≫ termIso E 0 q

def koszulIn (q : ℕ) : tensor (sym E q) (det E) ⟶ tensor (sym E (q + 1)) E :=
  (termIso E 2 q).hom ≫ (attachSections X).map (rawD (rawSections E) 1 q) ≫
    (middleIso E (q + 1)).inv

def koszulOut (q : ℕ) : tensor (sym E (q + 1)) E ⟶ sym E (q + 2) :=
  (middleIso E (q + 1)).hom ≫ (attachSections X).map (rawD (rawSections E) 0 (q + 1)) ≫
    (lastIso E (q + 2)).inv

variable [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]

theorem koszul_sequence (q : ℕ) :
    ∃ w : koszulIn E q ≫ koszulOut E q = 0,
      (ShortComplex.mk (koszulIn E q) (koszulOut E q) w).ShortExact := by
  let P := rawSections E
  have h : ∀ x : X, ∃ U : Opens X, x ∈ U ∧
      exactOnSubopens (X := TopCat.of X) (Osharp := X.sheaf) (rawD P 1 q) (rawD P 0 (q + 1)) U := by
    intro x
    obtain ⟨U, hx, hU⟩ := binary_frames E x
    refine ⟨U, hx, fun V hV => ?_⟩
    obtain ⟨b⟩ := hU V hV
    exact raw_exact P q (Opposite.op V) b
  obtain ⟨w, hw⟩ := exact_sheafify (X := TopCat.of X) (Osharp := X.sheaf)
    (rawD P 1 q) (rawD P 0 (q + 1)) (raw_comp P q) h
  exact transport_short_exact (termIso E 2 q) (middleIso E (q + 1)) (lastIso E (q + 2))
    _ _ w hw

/-- All four inputs to the symmetric-power Euler recurrence, for the actual powers. -/
theorem koszulPowers : KoszulPowers E (sym E) :=
  ⟨sym_rank E, ⟨symZeroIso E⟩, ⟨symOneIso E⟩,
    fun q => ⟨koszulIn E q, koszulOut E q, koszul_sequence E q⟩⟩

end QHD.StacksBridge.Noether
