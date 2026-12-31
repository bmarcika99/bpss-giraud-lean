import QHD.StacksBridge.SurfaceRRBasic
import QHD.StacksBridge.CartierComponents
import QHD.StacksBridge.SectionsAtZero
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The constant map in algebraic degree zero

Use the canonical map from the field, so the resulting identification
is linear for exactly the scalar action used by surfaceH.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))

theorem forms_geometricallyReduced [Smooth p] : GeometricallyReduced p := by
  constructor
  intro L _ y Z fst snd h
  letI : Smooth snd := MorphismProperty.of_isPullback (P := @Smooth) h inferInstance
  exact SurfaceRR.reduced snd

def scalarSections : K →ₗ[K] OpenCech.globalSpace (RingHom.id K) p (structureModule X) where
  toFun k := baseRingHom K p k
  map_add' c k := map_add (baseRingHom K p) c k
  map_smul' c k := by
    change baseRingHom K p (c * k) = baseRingHom K p c * baseRingHom K p k
    exact map_mul (baseRingHom K p) c k

section Proper

variable [IsProper p]

theorem scalarSections_bijective_of_isAlgClosed [IsAlgClosed K] [IsIntegral X] :
    Function.Bijective (scalarSections p) :=
  IsAlgClosed.ringHom_bijective_of_isIntegral (baseRingHom K p)
    (Stacks.AlgebraicGeometry.ProperGeomConnected.isIntegral_toSpecΓ_algebraMap p)

theorem scalarSections_bijective [GeometricallyReduced p] [GeometricallyConnected p] :
    Function.Bijective (scalarSections p) := by
  letI : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper K p
  exact ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop)

end Proper

def algebraicConstants (h : Function.Bijective (scalarSections p)) :
    K ≃ₗ[K] surfaceH p 0 (structureModule X) :=
  (LinearEquiv.ofBijective (scalarSections p) h).trans
    (OpenCech.atZero (RingHom.id K) p (structureModule X)).symm

end QHD.StacksBridge.HodgeComparison
