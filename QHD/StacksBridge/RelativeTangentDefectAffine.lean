import QHD.StacksBridge.RelativeTangentClosedFibre
import Mathlib.RingTheory.Smooth.Basic

/-! # The affine module of the actual tangent defect

On an affine chart the cokernel of the canonical tangent comparison is
literally the quotient by the liftable derivations. Projectivity of the
ambient relative cotangent module implies that this cokernel vanishes:
this is the support argument on the smooth locus. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open QHD.StacksBridge.OpenCech
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000

variable {X X' S S' : Scheme.{u}}

/-- The actual cokernel projection is surjective on affine sections if
its kernel is the image of a quasi-coherent monomorphism. -/
theorem affine_cokernel_surjective {F G : X.Modules} (a : F ⟶ G)
    [CategoryTheory.Mono a] [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective ((cokernel.π a).app U) := by
  let C := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have he : C.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact a)
    (inferInstanceAs (CategoryTheory.Mono a))
    (inferInstanceAs (CategoryTheory.Epi (cokernel.π a)))
  exact OpenCech.lift_affine he hU

/-- Exactness on actual sections, not only equality of the cokernel's rank. -/
theorem affine_cokernel_exact {F G : X.Modules} (a : F ⟶ G)
    [CategoryTheory.Mono a] (U : X.Opens) :
    Function.Exact (a.app U) ((cokernel.π a).app U) := by
  let C := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have he : C.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact a)
    (inferInstanceAs (CategoryTheory.Mono a))
    (inferInstanceAs (CategoryTheory.Epi (cokernel.π a)))
  exact OpenCech.exact_app he U

/-- The section module of a cokernel is zero on an affine where the
original monomorphism is surjective. -/
theorem affine_cokernel_subsingleton {F G : X.Modules} (a : F ⟶ G)
    [CategoryTheory.Mono a] [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U)
    (ha : Function.Surjective (a.app U)) : Subsingleton Γ(cokernel a,U) := by
  have hz (x : Γ(cokernel a,U)) : x = 0 := by
    obtain ⟨y,rfl⟩ := affine_cokernel_surjective a hU x
    obtain ⟨z,rfl⟩ := ha y
    exact (affine_cokernel_exact a U (a.app U z)).mpr ⟨z,rfl⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The submodule of fibre derivations which is the range of the
canonical tangent map on this chart. The membership theorem below
characterizes it independently by literal reduction of derivations. -/
def affineLiftableDerivations (i : X' ⟶ X) [IsClosedImmersion i]
    (p' : X' ⟶ S') (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g)
    {U : X.Opens} (hU : IsAffineOpen U)
    {V' : S'.Opens} (hV' : IsAffineOpen V') (hUV' : i ⁻¹ᵁ U ≤ p' ⁻¹ᵁ V') :
    letI : Algebra Γ(S',V') Γ(X',i ⁻¹ᵁ U) := (p'.appLE V' (i ⁻¹ᵁ U) hUV').hom.toAlgebra
    Submodule Γ(X',i ⁻¹ᵁ U)
      (Derivation Γ(S',V') Γ(X',i ⁻¹ᵁ U) Γ(X',i ⁻¹ᵁ U)) := by
  letI : Algebra Γ(S',V') Γ(X',i ⁻¹ᵁ U) := (p'.appLE V' (i ⁻¹ᵁ U) hUV').hom.toAlgebra
  exact LinearMap.range ((relativeTangent_affine p' (hU.preimage i) hV' hUV').toLinearMap.comp
    (ExactSections.onRing (relativeTangentBaseChangeMap i p' p g h) (i ⁻¹ᵁ U)))

/-- The same submodule is the image of ambient relative derivations
under the actual quotient map of coordinate rings. -/
theorem mem_affineLiftableDerivations (i : X' ⟶ X) [IsClosedImmersion i]
    (p' : X' ⟶ S') (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    {U : X.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (hUV : U ≤ p ⁻¹ᵁ V)
    {V' : S'.Opens} (hV' : IsAffineOpen V') (hUV' : i ⁻¹ᵁ U ≤ p' ⁻¹ᵁ V') :
    letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
    letI : Algebra Γ(S',V') Γ(X',i ⁻¹ᵁ U) := (p'.appLE V' (i ⁻¹ᵁ U) hUV').hom.toAlgebra
    ∀ d : Derivation Γ(S',V') Γ(X',i ⁻¹ᵁ U) Γ(X',i ⁻¹ᵁ U),
      d ∈ affineLiftableDerivations i p' p g h hU hV' hUV' ↔
        ∃ D : Derivation Γ(S,V) Γ(X,U) Γ(X,U),
          ∀ r : Γ(X,U), d (i.app U r) = i.app U (D r) := by
  letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
  letI : Algebra Γ(S',V') Γ(X',i ⁻¹ᵁ U) := (p'.appLE V' (i ⁻¹ᵁ U) hUV').hom.toAlgebra
  intro d
  let e := relativeTangent_affine p' (hU.preimage i) hV' hUV'
  let c := relativeTangentBaseChangeMap i p' p g h
  have he : d ∈ affineLiftableDerivations i p' p g h hU hV' hUV' ↔
      e.symm d ∈ Set.range (c.app (i ⁻¹ᵁ U)) := by
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z,e.injective ?_⟩
      change e (c.app (i ⁻¹ᵁ U) z) = e (e.symm d)
      rw [e.apply_symm_apply]
      exact hz
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      change e (c.app (i ⁻¹ᵁ U) z) = d
      rw [hz,e.apply_symm_apply]
  rw [he,relativeTangentBaseChange_range_derivations i p' p g h hU hV hUV hV' hUV']
  change (∃ D : Derivation Γ(S,V) Γ(X,U) Γ(X,U),
    ∀ r : Γ(X,U), e (e.symm d) (i.app U r) = i.app U (D r)) ↔ _
  rw [e.apply_symm_apply]

/-- Compute the actual defect on the affine chart as the quotient by
liftable derivations. The second conjunct normalizes the identification
on classes of tangent sections, so it can be used in a stalk comparison. -/
theorem affine_tangentDefect_equiv (i : X' ⟶ X) [IsClosedImmersion i]
    (p' : X' ⟶ S') (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    [CategoryTheory.Mono (relativeTangentBaseChangeMap i p' p g h)]
    {U : X.Opens} (hU : IsAffineOpen U)
    {V' : S'.Opens} (hV' : IsAffineOpen V') (hUV' : i ⁻¹ᵁ U ≤ p' ⁻¹ᵁ V') :
    letI : Algebra Γ(S',V') Γ(X',i ⁻¹ᵁ U) := (p'.appLE V' (i ⁻¹ᵁ U) hUV').hom.toAlgebra
    let L := affineLiftableDerivations i p' p g h hU hV' hUV'
    ∃ e : (Derivation Γ(S',V') Γ(X',i ⁻¹ᵁ U) Γ(X',i ⁻¹ᵁ U) ⧸ L) ≃ₗ[Γ(X',i ⁻¹ᵁ U)]
        Γ(cokernel (relativeTangentBaseChangeMap i p' p g h),i ⁻¹ᵁ U),
      ∀ s : Γ(relativeTangentSheaf p',i ⁻¹ᵁ U),
        e (L.mkQ (relativeTangent_affine p' (hU.preimage i) hV' hUV' s)) =
          (cokernel.π (relativeTangentBaseChangeMap i p' p g h)).app (i ⁻¹ᵁ U) s := by
  letI : Algebra Γ(S',V') Γ(X',i ⁻¹ᵁ U) := (p'.appLE V' (i ⁻¹ᵁ U) hUV').hom.toAlgebra
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  letI : (relativeTangentSheaf p).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : ((Scheme.Modules.pullback i).obj (relativeTangentSheaf p)).IsQuasicoherent := inferInstance
  let V := i ⁻¹ᵁ U
  let c := relativeTangentBaseChangeMap i p' p g h
  let e := relativeTangent_affine p' (hU.preimage i) hV' hUV'
  let L := affineLiftableDerivations i p' p g h hU hV' hUV'
  let q := (ExactSections.onRing (cokernel.π c) V).comp e.symm.toLinearMap
  have hk (d : Derivation Γ(S',V') Γ(X',V) Γ(X',V)) : q d = 0 ↔ d ∈ L := by
    change (cokernel.π c).app V (e.symm d) = 0 ↔ d ∈ L
    rw [affine_cokernel_exact c V (e.symm d)]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨z,?_⟩
      change e (c.app V z) = d
      rw [hz,e.apply_symm_apply]
    · rintro ⟨z,hz⟩
      refine ⟨z,e.injective ?_⟩
      change e (c.app V z) = e (e.symm d)
      rw [e.apply_symm_apply]
      exact hz
  let m := L.liftQ q (fun d hd => LinearMap.mem_ker.mpr ((hk d).mpr hd))
  have hi : Function.Injective m := by
    intro x y he
    have hz : m (x-y) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨d,hd⟩ := L.mkQ_surjective (x-y)
    rw [← hd] at hz
    change q d = 0 at hz
    have hzero : L.mkQ d = 0 := by
      rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact (hk d).mp hz
    exact sub_eq_zero.mp (hd.symm.trans hzero)
  have hs : Function.Surjective m := by
    intro z
    obtain ⟨s,hs⟩ := affine_cokernel_surjective c (hU.preimage i) z
    refine ⟨L.mkQ (e s),?_⟩
    change (cokernel.π c).app V (e.symm (e s)) = z
    rw [e.symm_apply_apply,hs]
  refine ⟨LinearEquiv.ofBijective m ⟨hi,hs⟩,?_⟩
  intro s
  change (cokernel.π c).app V (e.symm (e s)) = (cokernel.π c).app V s
  rw [e.symm_apply_apply]

/-- Projectivity of the ambient cotangent module, rather than flatness
of the closed immersion, gives surjectivity of the tangent comparison.
Lift the functional along the surjective ring map. -/
theorem relativeTangentBaseChange_surjective_of_projective
    (i : X' ⟶ X) [IsClosedImmersion i] (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    {U : X.Opens} (hU : IsAffineOpen U)
    (proj : Module.Projective Γ(X,U) Γ(p.relativeDifferentials,U)) :
    Function.Surjective ((relativeTangentBaseChangeMap i p' p g h).app (i ⁻¹ᵁ U)) := by
  let V := i ⁻¹ᵁ U
  let B := Γ(X,U)
  let A := Γ(X',V)
  letI : Module B A := Module.compHom A (i.app U).hom
  letI : Module.Projective B Γ(p.relativeDifferentials,U) := proj
  let d := fibreDifferentialSection i p' p g h U
  let a := relativeCotangentBaseChange i p' p g h
  have hdadd (w w' : Γ(p.relativeDifferentials,U)) : d (w+w') = d w + d w' := by
    change a.hom.app V (fibreUnitSection i p.relativeDifferentials U (w+w')) = _
    have he : fibreUnitSection i p.relativeDifferentials U (w+w') =
        fibreUnitSection i p.relativeDifferentials U w + fibreUnitSection i p.relativeDifferentials U w' :=
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        p.relativeDifferentials).val.app (op U)).hom.map_add w w'
    rw [he,map_add] <;> rfl
  have hdsmul (r : B) (w : Γ(p.relativeDifferentials,U)) : d (r • w) = i.app U r • d w := by
    change a.hom.app V (fibreUnitSection i p.relativeDifferentials U (r • w)) = _
    rw [fibreUnitSection_smul,Scheme.Modules.Hom.app_smul] <;> rfl
  let q : B →ₗ[B] A := {
    toFun := i.app U
    map_add' := map_add _
    map_smul' := fun r b => by
      change i.app U (r*b) = i.app U r * i.app U b
      exact map_mul _ _ _ }
  intro v
  let ev := OpenCech.LinePairing.evaluate p'.relativeDifferentials (structureModule X') V v
  let m : Γ(p.relativeDifferentials,U) →ₗ[B] A := {
    toFun := fun w => ev (d w)
    map_add' := fun w w' => by
      change ev (d (w+w')) = ev (d w) + ev (d w')
      rw [hdadd,map_add]
    map_smul' := fun r w => by
      change ev (d (r • w)) = i.app U r • ev (d w)
      rw [hdsmul,map_smul] }
  obtain ⟨l,hl⟩ := Module.projective_lifting_property q m (i.app_surjective U hU)
  let e := affineDualSections p.relativeDifferentials hU
  let s := e.symm l
  apply (relativeTangentBaseChange_range i p' p g h hU v).mpr
  refine ⟨s,fun w => ?_⟩
  have hw := LinearMap.congr_fun hl w
  change i.app U (l w) = ev (d w) at hw
  change ev (d w) = i.app U (e s w)
  rw [show e s = l from e.apply_symm_apply l]
  exact hw.symm

/-- On an affine smooth chart the projectivity condition follows from
formal smoothness of the coordinate algebra (01V3 and the affine
cotangent comparison). -/
theorem relativeCotangent_projective_of_formallySmooth (p : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ p ⁻¹ᵁ V)
    (hs : letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
          Algebra.FormallySmooth Γ(S,V) Γ(X,U)) :
    Module.Projective Γ(X,U) Γ(p.relativeDifferentials,U) := by
  letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
  letI : Algebra.FormallySmooth Γ(S,V) Γ(X,U) := hs
  let e : KaehlerDifferential Γ(S,V) Γ(X,U) ≃ₗ[Γ(X,U)] Γ(p.relativeDifferentials,U) :=
    (Stacks.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
      p hU hUV hV).choose.symm.toLinearEquiv
  letI : Module.Projective Γ(X,U) (KaehlerDifferential Γ(S,V) Γ(X,U)) := inferInstance
  exact Module.Projective.of_equiv e

end QHD.StacksBridge

#print axioms QHD.StacksBridge.affine_cokernel_surjective
#print axioms QHD.StacksBridge.affine_cokernel_exact
#print axioms QHD.StacksBridge.affine_cokernel_subsingleton
#print axioms QHD.StacksBridge.mem_affineLiftableDerivations
#print axioms QHD.StacksBridge.affine_tangentDefect_equiv
#print axioms QHD.StacksBridge.relativeTangentBaseChange_surjective_of_projective
#print axioms QHD.StacksBridge.relativeCotangent_projective_of_formallySmooth
