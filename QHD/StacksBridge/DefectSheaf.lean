import QHD.Deformation.DefectRestriction
import QHD.StacksBridge.AffineSupport
import QHD.StacksBridge.SurfaceField
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.ClosedPushforward.Basic
import StacksFrontier.AlgebraicGeometry.ClosedImmersion.DerivedPushforwardComparison
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

/-! # The tangent modification on the compactification

The sheaf supported at the singularity is constructed by pushing forward
the module of nonliftable derivations on its annihilator subscheme.
The only local input to the projection is restriction of the central
tangent module to that subscheme. The kernel is constructed here. Its
comparison with the special fibre of the relative tangent sheaf is a
separate geometric question.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge
open QHD.Deformation

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

namespace AffineSupport

variable {R : CommRingCat.{u}} {N : (Spec R).Modules} [N.IsQuasicoherent]
    {M : ModuleCat.{u} R}

/-- Sheafify the map of modules using the counit on the source. -/
def fromSections (q : moduleSpecΓFunctor.obj N ⟶ M) : N ⟶ tilde M :=
  inv N.fromTildeΓ ≫ (tilde.functor R).map q

theorem fromSections_epi (q : moduleSpecΓFunctor.obj N ⟶ M) [Epi q] :
    Epi (fromSections q) := by
  letI : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have hInv : Epi (inv N.fromTildeΓ) := inferInstance
  have hMap : Epi ((tilde.functor R).map q) :=
    (Functor.preservesEpimorphisms_of_adjunction (tilde.adjunction (R := R))).preserves q
  unfold fromSections
  exact CategoryTheory.epi_comp' hInv hMap

variable {X : Scheme.{u}} (i : Spec R ⟶ X) [IsClosedImmersion i]
    {T : X.Modules} [T.IsQuasicoherent]

abbrev restrictionModule (i : Spec R ⟶ X) (T : X.Modules) : ModuleCat.{u} R :=
  moduleSpecΓFunctor.obj ((Scheme.Modules.pullback i).obj T)

def extendProjection (q : restrictionModule i T ⟶ M) :
    T ⟶ (Scheme.Modules.pushforward i).obj (tilde M) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app T ≫
    (Scheme.Modules.pushforward i).map
      (fromSections (N := (Scheme.Modules.pullback i).obj T) q)

theorem extendProjection_epi (q : restrictionModule i T ⟶ M) [Epi q] :
    Epi (extendProjection i (T := T) q) := by
  letI := Stacks.ClosedImmersion.epi_unit_app i T
  letI := fromSections_epi (N := (Scheme.Modules.pullback i).obj T) q
  letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) :=
    Stacks.ClosedImmersion.preservesFiniteColimits_pushforward i
  unfold extendProjection
  infer_instance

end AffineSupport

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {π : B →ₐ[K] A} {t : B}
    {X : Scheme.{u}} {p : X ⟶ Spec (.of K)} {T : X.Modules}
    {h : Function.Surjective π}

structure DefectEmbedding (p : X ⟶ Spec (.of K)) (h : Function.Surjective π) (t : B) where
  j : Spec (.of (defectRing h t)) ⟶ X
  closed : IsClosedImmersion j
  «over» : j ≫ p = Spec.map (CommRingCat.ofHom (defectScalars h t))

namespace DefectEmbedding

variable (Z : DefectEmbedding p h t)

abbrev sheaf : X.Modules :=
  (Scheme.Modules.pushforward Z.j).obj
    (tilde (R := .of (defectRing h t)) (supportedDefect h t))

theorem qc : Z.sheaf.IsQuasicoherent := by
  letI := Z.closed
  exact Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
    Z.j (tilde (R := .of (defectRing h t)) (supportedDefect h t))

def sections : surfaceH p 0 Z.sheaf ≃ₗ[K] liftingQuotient π t := by
  letI := Z.closed
  exact (AffineSupport.sections p Z.j (defectScalars h t) Z.«over» (supportedDefect h t)).trans
    (supportedEquiv h t)

theorem higher (n : ℕ) (hn : 0 < n) : Subsingleton (surfaceH p n Z.sheaf) := by
  letI := Z.closed
  exact AffineSupport.higher p Z.j (defectScalars h t) Z.«over»
    (tilde (R := .of (defectRing h t)) (supportedDefect h t)) n hn

abbrev Reduction (T : X.Modules) :=
  TangentReduction h t (AffineSupport.restrictionModule Z.j T)

variable [T.IsCoherent] (D : Z.Reduction T)

set_option maxHeartbeats 3000000 in
def quotient : T ⟶ Z.sheaf := by
  letI : IsClosedImmersion Z.j := Z.closed
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  let q : AffineSupport.restrictionModule Z.j T ⟶ supportedDefect h t :=
    (ModuleCat.homEquiv (R := defectRing h t)
      (M := AffineSupport.restrictionModule Z.j T)
      (N := supportedDefect h t)).symm D.projection
  exact AffineSupport.extendProjection (R := .of (defectRing h t)) Z.j (T := T)
    (M := supportedDefect h t) q

set_option maxHeartbeats 3000000 in
theorem quotient_epi : Epi (Z.quotient D) := by
  letI : IsClosedImmersion Z.j := Z.closed
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  let q : AffineSupport.restrictionModule Z.j T ⟶ supportedDefect h t :=
    (ModuleCat.homEquiv (R := defectRing h t)
      (M := AffineSupport.restrictionModule Z.j T)
      (N := supportedDefect h t)).symm D.projection
  letI : Epi q := (ModuleCat.epi_iff_surjective q).mpr D.projection_onto
  exact AffineSupport.extendProjection_epi (R := .of (defectRing h t)) Z.j (T := T)
    (M := supportedDefect h t) q

abbrev liftable : X.Modules := kernel (Z.quotient D)

def modification : PointQuotient p (Z.liftable D) T Z.sheaf where
  seq := ⟨kernel.ι (Z.quotient D),Z.quotient D,kernel.condition _,
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact (Z.quotient D))
      (inferInstanceAs (CategoryTheory.Mono (kernel.ι (Z.quotient D)))) (Z.quotient_epi D)⟩
  one := Z.higher 1 (by decide)
  two := Z.higher 2 (by decide)

variable [IsProper p]

theorem finite_liftable : SurfaceFinite p (Z.liftable D) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI := Z.qc
  letI : (Z.liftable D).IsCoherent := coherent_kernel_to_qc (Z.quotient D)
  exact surface_finite_of_proper p _

theorem euler :
    FiniteDimensional K (liftingQuotient π t) ∧
    surfaceEuler p T = surfaceEuler p (Z.liftable D) + Module.finrank K (liftingQuotient π t) := by
  obtain ⟨hfin,e⟩ := (Z.modification D).euler (Z.finite_liftable D)
    (surface_finite_of_proper p T)
  letI := hfin
  rw [Z.sections.finrank_eq] at e
  exact ⟨FiniteDimensional.of_injective Z.sections.symm.toLinearMap Z.sections.symm.injective,e⟩

end DefectEmbedding
end QHD.StacksBridge

#print axioms QHD.StacksBridge.AffineSupport.extendProjection_epi
#print axioms QHD.StacksBridge.DefectEmbedding.sections
#print axioms QHD.StacksBridge.DefectEmbedding.modification
#print axioms QHD.StacksBridge.DefectEmbedding.euler
