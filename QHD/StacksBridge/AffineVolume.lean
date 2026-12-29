import QHD.StacksBridge.CanonicalWedge
import QHD.StacksBridge.LinePairing
import QHD.Log.LineMatrix

/-! # The rational value of a log line section

Division by an affine equation is confined to the proof of bijectivity.
The test for the rational value takes values in the ambient structure
sheaf and commutes with restriction.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

namespace AffineVolume

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {L : X.Modules} {U W : X.Opens}

variable (p : X ⟶ Spec (.of K)) (inv : InvertibleLine (canonicalTwo p))
    (ev : Reduced.tensor L (canonicalTwo p) ≅ Reduced.sheaf E)

def value (U : X.Opens) (s : Γ(L,U)) (a b : Γ(X,U)) : Γ(X,U) :=
  Reduced.image E U
    (LinePairing.pair inv ev U s (CanonicalWedge.test p U a b))

theorem value_res (h : W ≤ U) (s : Γ(L,U)) (a b : Γ(X,U)) :
    value p inv ev W (res L h s) (X.presheaf.map (homOfLE h).op a)
      (X.presheaf.map (homOfLE h).op b) =
      X.presheaf.map (homOfLE h).op (value p inv ev U s a b) := by
  unfold value
  rw [← CanonicalWedge.test_res,LinePairing.pair_res]
  exact PresheafOfModules.naturality_apply (Reduced.inclusion E).val (homOfLE h).op
    (LinePairing.pair inv ev U s (CanonicalWedge.test p U a b))

variable [IsLocallyNoetherian X] [(structureModule X).IsCoherent]

theorem bivectors (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (hK : InvertibleLine (canonicalTwo (resolutionOver ρ f)))
    (e : Reduced.tensor L (canonicalTwo (resolutionOver ρ f)) ≅ Reduced.sheaf E)
    [(resolutionOver ρ f).relativeDifferentials.IsQuasicoherent]
    (V : X.affineOpens) [Algebra K Γ(X,V.val)] [IsDomain Γ(X,V.val)]
    (base : OverBase ρ f V.val) (x : ι → Γ(X,V.val))
    (eq : ∀ i t, t ∈ (E i).ideal V ↔ x i ∣ t) (nz : (∏ i, x i) ≠ 0) :
    ∃ g : Γ(L,V.val) ≃ₗ[Γ(X,V.val)] Volume.Bivectors K Γ(X,V.val), ∀ s a b,
      value (resolutionOver ρ f) hK e V.val s a b =
        (∏ i, x i) * g s (Volume.differentials K a b) := by
  let F := canonicalTwo (resolutionOver ρ f)
  letI : F.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _ F hK
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : (Reduced.sheaf E).IsQuasicoherent := Reduced.qc E
  obtain ⟨w,hw⟩ := CanonicalWedge.affine ρ f base V.property
  obtain ⟨q,hq⟩ := Reduced.divide V x eq nz
  let c := LinePairing.affine hK e V.property
  refine ⟨c.trans (LinearEquiv.arrowCongr w.symm q),?_⟩
  intro s a b
  change Reduced.image E V.val (LinePairing.pair hK e V.val s
    (CanonicalWedge.test (resolutionOver ρ f) V.val a b)) =
    (∏ i, x i) * q (LinePairing.pair hK e V.val s (w (Volume.differentials K a b)))
  rw [hw,hq]

end AffineVolume
end QHD.StacksBridge.OpenCech
