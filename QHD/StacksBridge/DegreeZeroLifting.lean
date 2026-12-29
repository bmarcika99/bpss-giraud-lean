import QHD.Geometry.PointedPeeling
import QHD.StacksBridge.DegreeZeroTwists
import QHD.StacksBridge.AffineComponentLifts
import QHD.StacksBridge.SectionsAtZero

/-! # Lifting sections from an exceptional component

The numerical induction is applied to the dimensions of the actual
cycle quotients. Stabilization transfers the vanishing to the resolution.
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

def origin (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent] :
    twisted E F 0 ≅ F :=
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : IsIso (cycleTwistι (integralCycleIdeal E 0) F) := by
    rw [integralCycleIdeal_zero]
    exact unit_twist_iso F
  asIso (cycleTwistι (integralCycleIdeal E 0) F)

def oneSection (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) [(structureModule X).IsCoherent] :
    fieldH ρ f 0 (twisted E (structureModule X) 0) :=
  (atZero ρ f _).symm ((origin E (structureModule X)).inv.app ⊤ (1 : Γ(X,⊤)))

theorem one_on [(structureModule X).IsCoherent] (U : X.Opens) :
    sectionsIso (origin E (structureModule X)) U
      (atOpen ρ f _ U (oneSection ρ f E)) = (1 : Γ(X,U)) := by
  let e := origin E (structureModule X)
  let z : globalSpace ρ f (twisted E (structureModule X) 0) :=
    e.inv.app ⊤ (1 : Γ(X,⊤))
  have hz : atZero ρ f (twisted E (structureModule X) 0)
      (oneSection ρ f E) = z :=
    (atZero ρ f (twisted E (structureModule X) 0)).apply_symm_apply z
  have he : sectionsIso e ⊤ z = (1 : Γ(X,⊤)) :=
    (sectionsIso e ⊤).apply_symm_apply (1 : Γ(X,⊤))
  change sectionsIso e U (res _ le_top
    (atZero ρ f (twisted E (structureModule X) 0) (oneSection ρ f E))) = _
  calc
    _ = sectionsIso e U (res _ le_top z) :=
      congrArg (fun t : globalSpace ρ f (twisted E (structureModule X) 0) =>
        sectionsIso e U (res _ le_top t)) hz
    _ = res (structureModule X) le_top (sectionsIso e ⊤ z) :=
      sectionsIso_res e le_top z
    _ = res (structureModule X) le_top (1 : Γ(X,⊤)) :=
      congrArg (fun t : Γ(structureModule X,⊤) => res (structureModule X) le_top t) he
    _ = (1 : Γ(X,U)) := map_one (scalars X U)

theorem multiple_of_zero [F.IsCoherent] (i : ι) (g : ComponentEquation E i U)
    (t : Γ(twisted E F 0,U.val)) (ht : (toBranch E F i).app U.val t = 0) :
    ∃ z, g.x • z = t := by
  letI := twisted_qc E F 0
  let I := integralCycleIdeal E (basisCycle i)
  have he : I.ideal U = Ideal.span {g.x} := by
    unfold I
    rw [ideal_basis]
    ext a
    exact (g.ideal a).trans Ideal.mem_span_singleton.symm
  apply (image_iff (F := twisted E F 0) I U g.x he t).mp
  exact (exact_app (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules)
    (cycleTwistι I (twisted E F 0))) U.val t).mp ht

theorem project_on (i : ι) (U : X.Opens) (s : fieldH ρ f 0 (twisted E F 0)) :
    atOpen ρ f _ U (restriction ρ f E F 0 (basisCycle i) s) =
      (toBranch E F i).app U (atOpen ρ f _ U s) :=
  atOpen_map ρ f U (toBranch E F i) s

theorem dim_one (o : ComponentTwists Y E M F 0) (i : ι) :
    Module.finrank K (fieldH ρ f 0 (onComponent E F 0 i)) = 1 := by
  have d := (dimensions_of_p1 ρ f E o.restrictions (B := 0) le_rfl i).1
  rw [Pi.zero_apply,CycleDimensions.irow_origin] at d
  change hDim ρ f 0 (onComponent E F 0 i) = 1
  omega

variable [IsProper f] [IsIntegral X] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V}

theorem one_ne (D : TangentCharts Y E M V) (i : ι) :
    restriction ρ f E (structureModule X) 0 (basisCycle i) (oneSection ρ f E) ≠ 0 := by
  intro h
  have hz := project_on i V.U (oneSection ρ f E)
  rw [h,map_zero] at hz
  obtain ⟨z,hz'⟩ := multiple_of_zero i (D.onU i) _ hz.symm
  have e := congrArg (sectionsIso (origin E (structureModule X)) V.U) hz'
  rw [map_smul,one_on] at e
  apply ((first_centers D).isPrime i).one_notMem
  exact ((D.onU i).ideal _).mpr ⟨sectionsIso (origin E (structureModule X)) V.U z,e.symm⟩

variable [IsLocalRing A] [IsNoetherianRing A]

theorem numerical (snc : D.transverse) (r : ExceptionalFamily f E)
    (rat : Subsingleton (fieldH ρ f 1 (structureModule X))) : M.RationalNumerical := by
  let O := structureModule X
  have a := (twists snc (unit_inv X) (unit_degree Y)).restrictions
  have hf := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E a)
  refine CycleDimensions.rational (dimensions_valid ρ f E O r hf)
    (dimensions_line ρ f E r a) ?_ ?_
  · rw [dimensions_origin]
    letI : Subsingleton (fieldH ρ f 1 O) := rat
    have hz : hDim ρ f 1 O = 0 := Module.finrank_zero_of_subsingleton
    rw [hz,Int.ofNat_zero]
  · intro T ht hn
    letI := (block_finite ρ f E O hf (B := 0) le_rfl ht).1
    exact image_pos (restriction ρ f E O 0 T)
      (restriction_witness ρ f E O (fun i => ⟨_,one_ne D i⟩) T ht hn)

theorem lifted (r : ExceptionalFamily f E) (hr : M.RationalNumerical) [F.IsCoherent]
    (o : ComponentTwists Y E M F 0) (i : ι) :
    ∃ s, restriction ρ f E F 0 (basisCycle i) s ≠ 0 := by
  have a := o.restrictions
  have hf := layers_finite_of_components ρ f E F (components_finite_of_p1 ρ f E a)
  have v := dimensions_valid ρ f E F r hf
  have h := CycleDimensions.at_component v (dimensions_line ρ f E r a) hr i
  have eq := CycleDimensions.full_image v (B := 0) le_rfl (basis_nonneg i) (by rwa [zero_add])
  change (Module.finrank K (LinearMap.range (restriction ρ f E F 0 (basisCycle i))) : ℤ) =
    (Module.finrank K (fieldH ρ f 0 (onComponent E F 0 i)) : ℤ) at eq
  rw [dim_one o i] at eq
  have hp : 0 < Module.finrank K (LinearMap.range (restriction ρ f E F 0 (basisCycle i))) :=
    by omega
  letI := Module.finite_of_finrank_pos hp
  obtain ⟨⟨z,⟨s,hs⟩⟩,hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  exact ⟨s,fun e => hz (Subtype.ext (hs.symm.trans e))⟩

end QHD.StacksBridge.OpenCech.Pluri
