import QHD.StacksBridge.PowerModels
import QHD.StacksBridge.CanonicalWedge

/-! # The value of an inverse volume on the resolution

Evaluation on every exact wedge determines the same rational coefficient
on every open. The local generator of the canonical module is computed
without assuming a global pluricanonical section.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F G L J : X.Modules}

open QHD.Log.Pluri QHD.Log.Divisorial
variable [IsProper f] [IsIntegral X] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V}
variable [Algebra ℚ K] [CharZero K] [Algebra K X.functionField]
variable [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
    (resolutionOver ρ f).relativeDifferentials 2]

open QHD.Log.Volume

variable (h : Coefficients ρ f) (d : PowerData K X.functionField M)
    (a : InvertibleLine (canonicalTwo (resolutionOver ρ f)))
    (e : Reduced.tensor J (canonicalTwo (resolutionOver ρ f)) ≅ structureModule X)

def CanonicalAt (h : Coefficients ρ f) (c : Coordinates K X.functionField)
    (x : X) (z : X.functionField) : Prop :=
  z ≠ 0 ∧ canonical c (ring h x) = Submodule.span (ring h x) {z}

theorem CanonicalAt.compare {c : Coordinates K X.functionField} {x : X}
    {h : Coefficients ρ f} {z t : X.functionField}
    (b : CanonicalAt h c x z) (u : CanonicalAt h c x t) :
    SameOrder (ring h x) z t := by
  obtain ⟨hz,he⟩ := b
  obtain ⟨ht,hf⟩ := u
  obtain ⟨p,q⟩ := unit_of_span hz ht (he.symm.trans hf)
  rw [inv_div] at q
  exact ⟨hz,ht,p,q⟩

def evaluate (U : X.Opens) (s : Γ(J,U)) (x y : Γ(X,U)) : Γ(X,U) :=
  LinePairing.pair a e U s (CanonicalWedge.test (resolutionOver ρ f) U x y)

theorem evaluate_res {U W : X.Opens} (l : W ≤ U) (s : Γ(J,U)) (x y : Γ(X,U)) :
    evaluate a e W (res J l s) (X.presheaf.map (homOfLE l).op x)
      (X.presheaf.map (homOfLE l).op y) =
      X.presheaf.map (homOfLE l).op (evaluate a e U s x y) := by
  unfold evaluate
  rw [← CanonicalWedge.test_res,LinePairing.pair_res] <;> rfl

theorem inverse_piece (P : Piece E V) :
    ∃ B : Value P.j Γ(J,P.face.val),
      (∀ s x y, P.j (evaluate a e P.face.val s x y) =
        B.val s * jacobian d.coordinates (P.j x) (P.j y)) ∧
      ∀ x : P.face.val, ∃ z, CanonicalAt h d.coordinates x.val z ∧
        B.Local (P.face.property.primeIdealOf x).asIdeal (ring h x.val) z⁻¹ := by
  letI := P.ne
  let R := Γ(X,P.face.val)
  letI : Algebra K R := sectionAlgebra ρ f P.face.val
  have base : OverBase ρ f P.face.val := sectionAlgebra_overBase ρ f P.face.val
  have sc : ∀ k, P.j (algebraMap K R k) = algebraMap K X.functionField k :=
    constants h P.face.val
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base P.face.property
  letI : Module.Finite R (KaehlerDifferential K R) := hf
  letI : Module.Projective R (KaehlerDifferential K R) := hp
  letI := qc a
  letI := qc (unit_inv X)
  letI := Tangent.cotangent_qc (resolutionOver ρ f)
  obtain ⟨w,hw⟩ := CanonicalWedge.affine ρ f base P.face.property
  let m := LinePairing.affine a e P.face.property
  let q : Γ(J,P.face.val) ≃ₗ[R] Bivectors K R :=
    m.trans (LinearEquiv.arrowCongr w.symm (LinearEquiv.refl R R))
  have test (s : Γ(J,P.face.val)) (x y : R) :
      q s (differentials K x y) = evaluate a e P.face.val s x y := by
    change LinePairing.pair a e P.face.val s (w (differentials K x y)) = _
    rw [hw] <;> rfl
  obtain ⟨b,hb⟩ := bivector (j := P.j) (generic_fraction P.face.property) sc d.coordinates
  let B : Value P.j Γ(J,P.face.val) := {
    val := b.val.comp q.toLinearMap.toAddMonoidHom
    scale := by intro r s; change b.val (q (r • s)) = _; rw [map_smul,b.scale] <;> rfl
    inj := b.inj.comp q.injective }
  refine ⟨B,?_,?_⟩
  · intro s x y
    rw [← test]
    exact hb (q s) x y
  · intro x
    obtain ⟨z,nz,hz,t,l,hl,ht⟩ := bivector_local (generic_fraction P.face.property) sc
      (atPoint h P.face.property x) d b hb
    refine ⟨z,⟨nz,hz⟩,q.symm t,l.comp q.toLinearMap,?_,?_⟩
    · change l (q (q.symm t)) ∉ _
      rwa [q.apply_symm_apply]
    · change SameOrder _ (b.val (q (q.symm t))) _
      rwa [q.apply_symm_apply]

include a e in
theorem inverse_model (E : ι → X.IdealSheafData) (V : Cover X) :
    ∃ B : Model E V J, ∀ P : Piece E V, ∀ x : P.face.val,
      ∃ z, CanonicalAt h d.coordinates x.val z ∧ HasValue h B P x z⁻¹ := by
  choose b eq localval using fun P : Piece E V => inverse_piece h d a e P
  have nat (P Q : Piece E V) (l : Q.face.val ≤ P.face.val) (s : Γ(J,P.face.val)) :
      (b Q).val (res J l s) = (b P).val s := by
    letI := P.ne
    letI := Q.ne
    letI : Algebra K Γ(X,P.face.val) := sectionAlgebra ρ f P.face.val
    have sc : ∀ k, P.j (algebraMap K Γ(X,P.face.val) k) = algebraMap K X.functionField k :=
      constants h P.face.val
    obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f
      (sectionAlgebra_overBase ρ f P.face.val) P.face.property
    letI : Module.Finite Γ(X,P.face.val) (KaehlerDifferential K Γ(X,P.face.val)) := hf
    letI : Module.Projective Γ(X,P.face.val) (KaehlerDifferential K Γ(X,P.face.val)) := hp
    apply QHD.Log.Volume.detect (j := P.j) (generic_fraction P.face.property) sc d.coordinates
    intro x y
    have hr (z : Γ(X,P.face.val)) : Q.j (X.presheaf.map (homOfLE l).op z) = P.j z :=
      generic_res l z
    rw [← eq P s,← hr x,← hr y,← eq Q,evaluate_res,hr]
  exact ⟨⟨b,nat⟩,localval⟩

end QHD.StacksBridge.OpenCech.Pluri
