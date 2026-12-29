import QHD.StacksBridge.CommonLineValue
import QHD.StacksBridge.ScalarOpen
import QHD.StacksBridge.SurfaceDifferentials
import QHD.StacksBridge.TangentCharts
import QHD.StacksBridge.SurfaceField

/-! # The three rational field frames from the cotangent sheaf

Only the two line frames on the larger affines are supplied. A single
nonzero comparison fixes their relative normalization. Restriction
also gives the scalar localizations on the overlap.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {T S L N : X.Modules} {U W : X.affineOpens} {V : Cover X}
    [Algebra ℚ K] [CharZero K] {H : Type w} [Field H] [Algebra K H]
    {d : PowerData K H M} {B : ParameterAtlas d}

structure ScalarFrames (D : TangentCharts Y E M V) [IsProper f] (L : X.Modules)
    (B : ParameterAtlas d) where
  left : ScalarOpen ρ f E L B ⟨V.U,V.affineU⟩
  right : ScalarOpen ρ f E L B ⟨V.V,V.affineV⟩
  overlap : AffineRingData E B.atlas ⟨V.over,V.affine_intersection f⟩
  left_res : ∀ s, overlap.j (X.presheaf.map (homOfLE V.l).op s) = left.ringData.j s
  right_res : ∀ s, overlap.j (X.presheaf.map (homOfLE V.r).op s) = right.ringData.j s
  value : CommonLineValue overlap V.l V.r left.line right.line
  left_local : left.Local
  right_local : right.Local
  other : overlap.places.other ⊆ left.ringData.places.other ∨
    overlap.places.other ⊆ right.ringData.places.other
  ordinary : B.atlas.ordinary ⊆ left.ringData.places.other ∪ right.ringData.places.other

variable [(structureModule X).IsCoherent] [IsProper f]

def TangentCharts.transverse (D : TangentCharts Y E M V) : Prop :=
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  D.ambient.SNC

variable [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
    (resolutionOver ρ f).relativeDifferentials 2]
    [(tangentSheaf (resolutionOver ρ f)).IsQuasicoherent]

theorem ScalarOpen.tangent_fields [Algebra K Γ(X,U.val)]
    (R : ScalarOpen ρ f E L B U) (l : R.Local) (base : OverBase ρ f U.val)
    (P : NormalPresentation Y M (tangentSheaf (resolutionOver ρ f))) [P.logSheaf.IsCoherent]
    (G : NormalChart Y E U) (C : CartierConfiguration Y E M)
    (eq : ∀ x, P.derivative.app U.val x = (G.affine C (Tangent.action ρ f base)).normal x) :
    ∃ c : AffineFrame ρ f R.ringData P.logSheaf (Rows.fields d.plane),
      (G.affine C (Tangent.action ρ f base)).MatchesColumns
        (ExactSections.onRing (kernel.ι P.derivative) U.val) c.matrix := by
  letI : (resolutionOver ρ f).relativeDifferentials.IsQuasicoherent :=
    Tangent.cotangent_qc (resolutionOver ρ f)
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base U.property
  letI : Module.Finite Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hf
  letI : Module.Projective Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hp
  let a := G.affine C (Tangent.action ρ f base)
  obtain ⟨onto,ex⟩ := P.affine_kernel U a.normal eq
  exact R.exists_fields (N := normalSum Y M) (T := tangentSheaf (resolutionOver ρ f))
    l base a (fun i => (G.eqn i).ideal) (Tangent.action_bijective ρ f base U.property)
    onto (kernel.ι P.derivative) ex

namespace ScalarFrames

variable {D : TangentCharts Y E M V} (R : ScalarFrames D L B)

include R in
theorem realize [L.IsCoherent] [IsNoetherianRing A] [(tangentSheaf (resolutionOver ρ f)).IsCoherent]
    (h : D.transverse) :
    letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
    letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
    letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
    letI : (D.ambient.equations h).presentation.logSheaf.IsCoherent :=
      (D.ambient.equations h).log_coherent
    ∃ G : AmbientFrames D.ambient h L B, G.frames.cover.Exhausts := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  letI : L.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent L
  obtain ⟨z,lz,rz⟩ := R.value.glue R.left_res R.right_res R.other
  let Z : ScalarOpen ρ f E L B ⟨V.over,V.affine_intersection f⟩ := ⟨R.overlap,z⟩
  have hz : Z.Local := by
    rcases R.other with l|r
    · exact R.left.local_res Z lz l R.left_local
    · exact R.right.local_res Z rz r R.right_local
  let u : OverBase ρ f V.U := sectionAlgebra_overBase ρ f V.U
  let v : OverBase ρ f V.V := sectionAlgebra_overBase ρ f V.V
  let w : OverBase ρ f V.over := sectionAlgebra_overBase ρ f V.over
  let P := (D.ambient.equations h).presentation
  letI : P.logSheaf.IsCoherent := (D.ambient.equations h).log_coherent
  obtain ⟨a,ha⟩ := R.left.tangent_fields R.left_local u P D.ambient.first D.divisors P.on_left
  obtain ⟨b,hb⟩ := R.right.tangent_fields R.right_local v P D.ambient.second D.divisors P.on_right
  obtain ⟨c,hc⟩ := Z.tangent_fields hz w P D.ambient.both D.divisors
    P.on_overlap
  let g := D.ambient.both.affine D.divisors D.ambient.common
  let inc := kernel.ι P.derivative
  have lu := R.left.compatible (N := normalSum Y M) Z lz inc
    (D.ambient.equations h).left g D.ambient.left_res a c ha hc
  have rv := R.right.compatible (N := normalSum Y M) Z rz inc
    (D.ambient.equations h).right g D.ambient.right_res b c hb hc
  let G : AmbientFrames D.ambient h L B := {
    left := R.left.framed a
    right := R.right.framed b
    overlap := Z.framed c
    left_res := lu
    right_res := rv
    left_columns := ha
    right_columns := hb
    left_local := R.left_local.1
    right_local := R.right_local.1
    other := R.other }
  exact ⟨G,R.ordinary⟩

end ScalarFrames
end QHD.StacksBridge.OpenCech
