import QHD.StacksBridge.RelativeTangentBaseChange
import QHD.StacksBridge.DefectSheaf
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackAlgebraIso

/-! # Closed-fibre reduction on affine sections

The canonical comparison for relative tangent sheaves has an evaluation
formula even when the fibre immersion is not flat. For a closed immersion,
sections of the pulled-back coherent sheaf on the inverse image of an
ambient affine open are reductions of ambient sections. These two facts
identify the image of the canonical comparison, not merely an abstract
module of the same dimension.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction Stacks.SheafHomPullback
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000

variable {X X' S S' : Scheme.{u}}

/-- Divide a linear functional whose values all belong to a regular
principal ideal. No projectivity of the source module is needed. -/
theorem linearFunctional_divide {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (t : R) (reg : IsRegular t) (l : M →ₗ[R] R)
    (h : ∀ v, l v ∈ Ideal.span {t}) : ∃ e : M →ₗ[R] R, l = t • e := by
  classical
  have hd (v : M) : ∃ b : R, l v = t * b := Ideal.mem_span_singleton.mp (h v)
  choose q hq using hd
  let e : M →ₗ[R] R :=
    { toFun := q
      map_add' := by
        intro v w
        apply reg.left
        change t * q (v + w) = t * (q v + q w)
        rw [mul_add, ← hq (v + w), ← hq v, ← hq w, map_add]
      map_smul' := by
        intro r v
        apply reg.left
        change t * q (r • v) = t * (r * q v)
        calc
          t * q (r • v) = l (r • v) := (hq _).symm
          _ = r * l v := l.map_smul r v
          _ = t * (r * q v) := by rw [hq v]; ring }
  exact ⟨e, LinearMap.ext (fun v => hq v)⟩

/-- The pullback unit on sections over an entire inverse image. -/
abbrev fibreUnitSection (i : X' ⟶ X) (F : X.Modules) (U : X.Opens)
    (s : Γ(F,U)) : Γ((Scheme.Modules.pullback i).obj F,i ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F).val.app (op U) s

theorem fibreUnitSection_smul (i : X' ⟶ X) (F : X.Modules) (U : X.Opens)
    (r : Γ(X,U)) (s : Γ(F,U)) :
    fibreUnitSection i F U (r • s) = i.app U r • fibreUnitSection i F U s := by
  have e := (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F).val.app
    (op U)).hom.map_smul r s
  first
  | exact e
  | exact e.trans (ModuleCat.restrictScalars.smul_def _ _ _)

/-- Closed immersion gives an epimorphism onto the pushforward of the
pullback. Its kernel is coherent on a locally Noetherian scheme; affine
vanishing therefore gives surjectivity on actual sections. -/
theorem fibreUnitSection_surjective (i : X' ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] (F : X.Modules) [F.IsCoherent]
    {U : X.Opens} (hU : IsAffineOpen U) : Function.Surjective (fibreUnitSection i F U) := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  letI : ((Scheme.Modules.pullback i).obj F).IsQuasicoherent := inferInstance
  let G := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)
  letI : G.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom i _
  let a : F ⟶ G := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F
  letI : Epi a := Stacks.ClosedImmersion.epi_unit_app i F
  letI : (kernel a).IsCoherent := coherent_kernel_to_qc a
  letI : (kernel a).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  let C := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have he : C.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact a) inferInstance inferInstance
  exact OpenCech.lift_affine he hU

/-- Evaluation of a tangent section on a cotangent section. The same
map is defined on nonaffine opens; on affines it is a linear equivalence
in the tangent argument (`affineDualSections`). -/
abbrev tangentEvaluation (p : X ⟶ S) (U : X.Opens)
    (s : Γ(relativeTangentSheaf p,U)) (w : Γ(p.relativeDifferentials,U)) : Γ(X,U) :=
  OpenCech.LinePairing.evaluate p.relativeDifferentials (structureModule X) U s w

/-- The canonical pullback of a relative differential section, with the
cotangent base-change isomorphism included. -/
abbrev fibreDifferentialSection (i : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback i p' p g) (U : X.Opens)
    (w : Γ(p.relativeDifferentials,U)) : Γ(p'.relativeDifferentials,i ⁻¹ᵁ U) :=
  (relativeCotangentBaseChange i p' p g h).hom.app (i ⁻¹ᵁ U)
    (fibreUnitSection i p.relativeDifferentials U w)

/-- Literal evaluation formula for the canonical tangent comparison.
In particular no flatness of the closed immersion enters this identity. -/
theorem relativeTangentBaseChange_eval (i : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback i p' p g) (U : X.Opens)
    (s : Γ(relativeTangentSheaf p,U)) (w : Γ(p.relativeDifferentials,U)) :
    tangentEvaluation p' (i ⁻¹ᵁ U)
      ((relativeTangentBaseChangeMap i p' p g h).app (i ⁻¹ᵁ U)
        (fibreUnitSection i (relativeTangentSheaf p) U s))
      (fibreDifferentialSection i p' p g h U w) =
    i.app U (tangentEvaluation p U s w) := by
  let f := i.toLRSHom.toShHom
  let F := p.relativeDifferentials
  let G := structureModule X
  let H := dualModel F
  let H' := fibreDualModel i p' p g h
  let c := canonicalPullbackSheafHomComparison f F G H H'
  let b := modulePullbackObjUnitIso f
  let V := i ⁻¹ᵁ U
  let adj := modulePullbackPushforwardAdjunction f
  let z := (relativeTangentBaseChangeMap i p' p g h).app V
    (fibreUnitSection i (relativeTangentSheaf p) U s)
  have hs : (adj.homEquiv H.obj H'.obj c.hom).val.app (op U) s = z := by
    exact congrArg (fun m => m.val.app (op U) s)
      (adj.homEquiv_unit (f := c.hom))
  have he := c.map_sections U U (𝟙 U) s w
  rw [show (opensMap f).map (𝟙 U) = 𝟙 V from Subsingleton.elim _ _, hs] at he
  change b.inv.val.app (op V)
      (tangentEvaluation p' V z (fibreDifferentialSection i p' p g h U w)) =
    fibreUnitSection i G U (tangentEvaluation p U s w) at he
  have hb (v : Γ(structureModule X',V)) :
      b.hom.val.app (op V) (b.inv.val.app (op V) v) = v :=
    congrArg (fun m => m.val.app (op V) v) b.inv_hom_id
  change tangentEvaluation p' V z (fibreDifferentialSection i p' p g h U w) = _
  exact (hb (tangentEvaluation p' V z (fibreDifferentialSection i p' p g h U w))).symm.trans
    ((congrArg (fun q => b.hom.val.app (op V) q) he).trans
      (Stacks.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit f (op U)
        (tangentEvaluation p U s w)))

/-- The range of the actual tangent comparison consists exactly of
those fibre sections whose evaluations on reduced differentials are
reductions of a single ambient relative tangent section. -/
theorem relativeTangentBaseChange_range (i : X' ⟶ X) [IsClosedImmersion i]
    (p' : X' ⟶ S') (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    {U : X.Opens} (hU : IsAffineOpen U) (v : Γ(relativeTangentSheaf p',i ⁻¹ᵁ U)) :
    v ∈ Set.range ((relativeTangentBaseChangeMap i p' p g h).app (i ⁻¹ᵁ U)) ↔
    ∃ s : Γ(relativeTangentSheaf p,U), ∀ w : Γ(p.relativeDifferentials,U),
      tangentEvaluation p' (i ⁻¹ᵁ U) v (fibreDifferentialSection i p' p g h U w) =
      i.app U (tangentEvaluation p U s w) := by
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  letI : p.relativeDifferentials.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation
      p.relativeDifferentials (Scheme.Hom.isFinitePresentation_relativeDifferentials p)
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨s,rfl⟩ := fibreUnitSection_surjective i (relativeTangentSheaf p) hU z
    exact ⟨s, relativeTangentBaseChange_eval i p' p g h U s⟩
  · rintro ⟨s,hs⟩
    refine ⟨fibreUnitSection i (relativeTangentSheaf p) U s,?_⟩
    let V := i ⁻¹ᵁ U
    have hV : IsAffineOpen V := hU.preimage i
    let e := affineDualSections p'.relativeDifferentials hV
    apply e.injective
    apply LinearMap.ext
    intro w
    let a := relativeCotangentBaseChange i p' p g h
    have ha : Function.Surjective (a.hom.app V) :=
      fun x => ⟨a.inv.app V x, congrArg (fun m => m.app V x) a.inv_hom_id⟩
    obtain ⟨w₀,rfl⟩ := ha w
    obtain ⟨w₁,rfl⟩ := fibreUnitSection_surjective i p.relativeDifferentials hU w₀
    exact (relativeTangentBaseChange_eval i p' p g h U s w₁).trans (hs w₁).symm

end QHD.StacksBridge

#print axioms QHD.StacksBridge.linearFunctional_divide
#print axioms QHD.StacksBridge.fibreUnitSection_smul
#print axioms QHD.StacksBridge.fibreUnitSection_surjective
#print axioms QHD.StacksBridge.relativeTangentBaseChange_eval
#print axioms QHD.StacksBridge.relativeTangentBaseChange_range
