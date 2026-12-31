import QHD.StacksBridge.SurfaceEuler
import QHD.Geometry.ExactDimensions
import StacksFrontier.Topology.Sheaves.Cohomology.Leray.FirstQuadrantAbutment
import StacksFrontier.Topology.Sheaves.Cohomology.Leray.FirstQuadrantAbutmentLowDegrees

/-! # Constructing the QHD Leray edge data from a first-quadrant spectral sequence

The Stacks first-quadrant abutment already supplies the five-term exact sequence
`E₂^{1,0} → H¹ → E₂^{0,1} → E₂^{2,0} → H²`.
This file transports that sequence to the four cohomology groups used by `LerayEdge`.
The final surjectivity of `H²(Y,f_*F) → H²(X,F)` follows when the other two graded
pieces of total degree two, `E∞^{0,2}` and `E∞^{1,1}`, vanish.
-/

noncomputable section

universe u

namespace QHD.StacksBridge

open QHD.Geometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Cohomology.Leray

variable {K : Type u} [Field K]

/-- Exactness is invariant under independent linear equivalences of the three terms. -/
theorem exactAt_conjugate
    {A B C A' B' C' : Type u}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    [AddCommGroup C'] [Module K C']
    (eA : A ≃ₗ[K] A') (eB : B ≃ₗ[K] B') (eC : C ≃ₗ[K] C')
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : ExactAt f g) :
    ExactAt (eB.toLinearMap.comp (f.comp eA.symm.toLinearMap))
      (eC.toLinearMap.comp (g.comp eB.symm.toLinearMap)) := by
  apply exact_at_of_function
  intro y
  change eC (g (eB.symm y)) = 0 ↔
    ∃ x, eB (f (eA.symm x)) = y
  constructor
  · intro hy
    have hz : g (eB.symm y) = 0 := eC.injective (by simpa using hy)
    have hker : eB.symm y ∈ LinearMap.ker g := LinearMap.mem_ker.mpr hz
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (h.symm ▸ hker)
    refine ⟨eA x, ?_⟩
    change eB (f (eA.symm (eA x))) = y
    rw [eA.symm_apply_apply, hx]
    exact eB.apply_symm_apply y
  · rintro ⟨x, rfl⟩
    change eC (g (eB.symm (eB (f (eA.symm x))))) = 0
    rw [eB.symm_apply_apply]
    have hker : f (eA.symm x) ∈ LinearMap.ker g :=
      h ▸ (show f (eA.symm x) ∈ LinearMap.range f from ⟨_, rfl⟩)
    simp [LinearMap.mem_ker.mp hker]

/-- Read exactness of a short complex of modules as equality of range and kernel. -/
theorem exactAt_of_moduleCat_exact
    (S : ShortComplex (ModuleCat.{u} K)) (hS : S.Exact) :
    ExactAt S.f.hom S.g.hom :=
  exact_at_of_function ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS)

/-- A zero term on page two forces the corresponding infinity-page term to vanish,
provided no differential can enter it on page two. In the first-quadrant indexing this
is the inequality `p + 1 ≤ 2`. -/
theorem pageInfinity_isZero_of_pageTwo_isZero
    {C : Type u} [Category C] [Abelian C]
    (E : CohomologicalSpectralSequenceNat C 2) (p q : ℕ)
    (hp : (p : ℤ) + 1 ≤ 2)
    (h : IsZero ((E.page 2).X (p, q))) :
    IsZero (E.pageInfinity (p, q)) := by
  letI : E.HasEdgeMonoAtFrom (p, q) 2 :=
    CohomologicalSpectralSequenceNat.hasEdgeMonoAtFrom E (p, q) 2 hp (by omega)
  exact IsZero.of_mono (E.edgeMono (p, q) 2) h

namespace FirstQuadrantAbutment

/-- If the two other graded pieces of total degree two vanish, the transgression
`E₂^{2,0} → H²` is surjective. Indeed the filtration steps `F⁰H² ⊇ F¹H² ⊇ F²H²`
then coincide, and `F²H²` is the image of the transgression. -/
theorem transgression_surjective_of_vanishing
    {C : Type u} [Category C] [Abelian C]
    {E : CohomologicalSpectralSequenceNat C 2} {H : ℕ → C}
    (D : Stacks.Cohomology.Leray.FirstQuadrantAbutment E H)
    (h02 : IsZero (E.pageInfinity (0, 2)))
    (h11 : IsZero (E.pageInfinity (1, 1))) :
    Epi D.transgression := by
  have hC0 : IsZero (cokernel (D.ι 2 0)) := h02.of_iso (D.gradedIso 0 2).symm
  have hC1 : IsZero (cokernel (D.ι 2 1)) := h11.of_iso (D.gradedIso 1 1).symm
  letI : CategoryTheory.Mono (D.ι 2 0) := D.mono_ι 2 0
  letI : Epi (D.ι 2 0) := (Preadditive.epi_iff_isZero_cokernel _).mpr hC0
  have hIso0 : IsIso (D.ι 2 0) := isIso_of_mono_of_epi _
  letI : IsIso (D.ι 2 0) := hIso0
  letI : CategoryTheory.Mono (D.ι 2 1) := D.mono_ι 2 1
  letI : Epi (D.ι 2 1) := (Preadditive.epi_iff_isZero_cokernel _).mpr hC1
  have hIso1 : IsIso (D.ι 2 1) := isIso_of_mono_of_epi _
  letI : IsIso (D.ι 2 1) := hIso1
  change Epi (E.edgeEpi (2, 0) 2 ≫ (D.topGradedIso 2).hom ≫
    D.ι 2 1 ≫ D.ι 2 0 ≫ (D.topIso 2).hom)
  infer_instance

end FirstQuadrantAbutment

/-- Build the exact Leray edge package used in the QHD Euler comparison from a genuine
first-quadrant abutment. The four `e..` equivalences identify the relevant `E₂` terms with
cohomology on the target and the local defect module; `eH..` identify the abutment with
cohomology on the source. The two infinity-page vanishings in total degree two imply the
surjectivity required by `LerayEdge`. -/
noncomputable def LerayEdge.ofFirstQuadrantAbutment
    {Y Z : Scheme.{u}} (p : Y ⟶ Spec (.of K)) (q : Z ⟶ Spec (.of K))
    {V : Y.Modules} {W : Z.Modules} {R₁ : ModuleCat.{u} K}
    {E : CohomologicalSpectralSequenceNat (ModuleCat.{u} K) 2}
    {H : ℕ → ModuleCat.{u} K}
    (D : Stacks.Cohomology.Leray.FirstQuadrantAbutment E H)
    (e00 : ↑((E.page 2).X (0, 0)) ≃ₗ[K] ↑(surfaceH p 0 V))
    (e10 : ↑((E.page 2).X (1, 0)) ≃ₗ[K] ↑(surfaceH p 1 V))
    (e01 : ↑((E.page 2).X (0, 1)) ≃ₗ[K] ↑R₁)
    (e20 : ↑((E.page 2).X (2, 0)) ≃ₗ[K] ↑(surfaceH p 2 V))
    (eH0 : ↑(H 0) ≃ₗ[K] ↑(surfaceH q 0 W))
    (eH1 : ↑(H 1) ≃ₗ[K] ↑(surfaceH q 1 W))
    (eH2 : ↑(H 2) ≃ₗ[K] ↑(surfaceH q 2 W))
    (h02 : IsZero ((E.page 2).X (0, 2)))
    (h11 : IsZero ((E.page 2).X (1, 1))) :
    LerayEdge p q V W R₁ := by
  let a : surfaceH p 1 V →ₗ[K] surfaceH q 1 W :=
    eH1.toLinearMap.comp (D.inflation.hom.comp e10.symm.toLinearMap)
  let b : surfaceH q 1 W →ₗ[K] R₁ :=
    e01.toLinearMap.comp (D.restriction.hom.comp eH1.symm.toLinearMap)
  let d : R₁ →ₗ[K] surfaceH p 2 V :=
    e20.toLinearMap.comp (((E.page 2).d (0, 1) (2, 0)).hom.comp e01.symm.toLinearMap)
  let c : surfaceH p 2 V →ₗ[K] surfaceH q 2 W :=
    eH2.toLinearMap.comp (D.transgression.hom.comp e20.symm.toLinearMap)
  have hS₁ : (ShortComplex.mk D.inflation D.restriction D.inflation_restriction).Exact :=
    D.exact_inflation_restriction
  have hS₂ : (ShortComplex.mk D.restriction ((E.page 2).d (0, 1) (2, 0))
      D.restriction_d).Exact := D.exact_restriction_d
  have hS₃ : (ShortComplex.mk ((E.page 2).d (0, 1) (2, 0)) D.transgression
      D.d_transgression).Exact := D.exact_d_transgression
  have hab₀ : ExactAt D.inflation.hom D.restriction.hom :=
    exactAt_of_moduleCat_exact _ hS₁
  have hbd₀ : ExactAt D.restriction.hom ((E.page 2).d (0, 1) (2, 0)).hom :=
    exactAt_of_moduleCat_exact _ hS₂
  have hdc₀ : ExactAt ((E.page 2).d (0, 1) (2, 0)).hom D.transgression.hom :=
    exactAt_of_moduleCat_exact _ hS₃
  have hab : ExactAt a b := exactAt_conjugate e10 eH1 e01 _ _ hab₀
  have hbd : ExactAt b d := exactAt_conjugate eH1 e01 e20 _ _ hbd₀
  have hdc : ExactAt d c := exactAt_conjugate e01 e20 eH2 _ _ hdc₀
  have hinj₀ : Function.Injective D.inflation.hom :=
    (ModuleCat.mono_iff_injective D.inflation).mp D.mono_inflation
  have hinj : Function.Injective a := by
    intro x y hxy
    have h₁ : D.inflation.hom (e10.symm x) = D.inflation.hom (e10.symm y) :=
      eH1.injective hxy
    have h₂ : e10.symm x = e10.symm y := hinj₀ h₁
    exact e10.symm.injective h₂
  have h02inf : IsZero (E.pageInfinity (0, 2)) :=
    pageInfinity_isZero_of_pageTwo_isZero E 0 2 (by omega) h02
  have h11inf : IsZero (E.pageInfinity (1, 1)) :=
    pageInfinity_isZero_of_pageTwo_isZero E 1 1 (by omega) h11
  have hsurj₀ : Function.Surjective D.transgression.hom :=
    (ModuleCat.epi_iff_surjective D.transgression).mp
      (FirstQuadrantAbutment.transgression_surjective_of_vanishing D h02inf h11inf)
  have hsurj : Function.Surjective c := by
    intro y
    obtain ⟨z, hz⟩ := hsurj₀ (eH2.symm y)
    refine ⟨e20 z, ?_⟩
    change eH2 (D.transgression.hom (e20.symm (e20 z))) = y
    rw [e20.symm_apply_apply, hz]
    exact eH2.apply_symm_apply y
  let degreeZero := (e00.symm.trans (Stacks.Cohomology.Leray.FirstQuadrantAbutment.zeroIso D).toLinearEquiv.symm).trans eH0
  exact ⟨degreeZero, a, b, d, c, hinj, hab, hbd, hdc, hsurj⟩

end QHD.StacksBridge

end
