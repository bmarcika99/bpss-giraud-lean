import QHD.StacksBridge.ExteriorSquarePairing
import QHD.StacksBridge.HolomorphicWedge
import QHD.StacksBridge.HolomorphicCotangentMap

/-! # The volume map of analytification

The pairing is defined for all Zariski opens. Passing through
sheafification allows a two-form to be a sum of wedges only locally.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf
  AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (p : X ⟶ Spec (.of ℂ)) (f : holoSpace V ⟶ X.toRingedSpace) (h : OverComplex p f)

def directPairing (U : X.Opens) :
    ((pairingSections (directForms f covectorLaw)).obj (op U)) [⋀^Fin 2]→ₗ[Γ(X,U)]
      ((pairingSections (directForms f volumeLaw)).obj (op U)) :=
  alternatingPair (R := Γ(X,U))
    (M := (pairingSections (directForms f covectorLaw)).obj (op U))
    (N := (pairingSections (directForms f volumeLaw)).obj (op U))
    (fun a b => holoWedge (U := holoOpen f U) a b)
    (holoWedge_add_left (U := holoOpen f U)) (holoWedge_add_right (U := holoOpen f U))
    (fun r => holoWedge_smul_left (U := holoOpen f U) (holomorphicValue f U r))
    (fun r => holoWedge_smul_right (U := holoOpen f U) (holomorphicValue f U r))
    (holoWedge_self (U := holoOpen f U))

variable {F : X.Modules} (φ : F ⟶ directForms f covectorLaw)

def pairOnOpen (U : X.Opens) :
    ((pairingSections F).obj (op U)) [⋀^Fin 2]→ₗ[Γ(X,U)]
      ((pairingSections (directForms f volumeLaw)).obj (op U)) :=
  (directPairing f U).compLinearMap (φ.val.app (op U)).hom

set_option maxHeartbeats 6400000 in
theorem pairOnOpen_restrict {U W : X.Opens} (i : W ≤ U)
    (v : Fin 2 → (pairingSections F).obj (op U)) :
    pairOnOpen f φ W (fun j => (pairingSections F).restrictₛₗ (homOfLE i).op (v j)) =
      (pairingSections (directForms f volumeLaw)).restrictₛₗ (homOfLE i).op
        (pairOnOpen f φ U v) := by
  -- First read the component maps in the native holomorphic section types.
  -- This avoids inferring the direct-image module carriers through congrArg₂.
  let k : holoOpen f W ≤ holoOpen f U := fun _ hx => i hx
  let a (j : Fin 2) : formsOver covectorLaw (holoOpen f U) :=
    φ.val.app (op U) (v j)
  let b (j : Fin 2) : formsOver covectorLaw (holoOpen f W) :=
    φ.val.app (op W) ((pairingSections F).restrictₛₗ (homOfLE i).op (v j))
  have hn (j : Fin 2) : b j = restrictForm covectorLaw k (a j) := by
    have e := PresheafOfModules.naturality_apply φ.val (homOfLE i).op (v j)
    exact e
  change holoWedge (U := holoOpen f W) (b 0) (b 1) =
    restrictForm volumeLaw k (holoWedge (a 0) (a 1))
  exact (congrArg₂ (holoWedge (U := holoOpen f W)) (hn 0) (hn 1)).trans
    (holoWedge_restrict k (a 0) (a 1)).symm

def rawVolumeMap : squarePresheaf F ⟶ pairingSections (directForms f volumeLaw) where
  app U := ModuleCat.ofHom (exteriorPower.alternatingMapLinearEquiv (pairOnOpen f φ U.unop))
  naturality {U W} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    exact alternatingPair_restrict (X.presheaf.map i).hom ((pairingSections F).restrictₛₗ i)
      ((pairingSections (directForms f volumeLaw)).restrictₛₗ i)
      (pairOnOpen f φ U.unop) (pairOnOpen f φ W.unop) (pairOnOpen_restrict f φ i.unop.le) z

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

def volumeMorphism : canonicalTwo p ⟶ directForms f volumeLaw :=
  descendPairing p.relativeDifferentials (directForms f volumeLaw)
    (rawVolumeMap f (cotangentMorphism p f h))

theorem volumeMorphism_wedge (U : X.Opens)
    (v : Fin 2 → (pairingSections p.relativeDifferentials).obj (op U)) :
    (volumeMorphism p f h).val.app (op U) (squareSection p.relativeDifferentials U v) =
      holoWedge (U := holoOpen f U)
        ((cotangentMorphism p f h).val.app (op U) (v 0))
        ((cotangentMorphism p f h).val.app (op U) (v 1)) :=
  (descendPairing_apply _ _ (rawVolumeMap f (cotangentMorphism p f h)) U v).trans
    (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti
      (pairOnOpen f (cotangentMorphism p f h) U) v)

theorem volumeMorphism_d (U : X.Opens) (a b : Γ(X,U)) :
    (volumeMorphism p f h).val.app (op U)
      (squareSection p.relativeDifferentials U
        ![p.universalRelativeDerivation.d (X := op U) a,
          p.universalRelativeDerivation.d (X := op U) b]) =
      holoWedge (regularDerivative f U a) (regularDerivative f U b) :=
  (volumeMorphism_wedge p f h U
    ![p.universalRelativeDerivation.d (X := op U) a,
      p.universalRelativeDerivation.d (X := op U) b]).trans
    (congrArg₂ (holoWedge (U := holoOpen f U))
      (cotangentMorphism_d p f h U a) (cotangentMorphism_d p f h U b))

end QHD.StacksBridge.HodgeComparison
