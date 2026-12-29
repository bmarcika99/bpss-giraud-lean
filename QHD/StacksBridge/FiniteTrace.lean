import QHD.StacksBridge.ProjectiveTrace
import QHD.StacksBridge.FibreGenerator
import StacksFrontier.AlgebraicGeometry.SerreAffinenessCriterion.ClosedPoints
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Affineness of the two generating opens

The associated projective morphism contracts no exceptional line. Its
fibre over the image of any closed point is therefore finite. Properness
and the open quasi-finite locus give finiteness of the morphism on all
of X, including over the punctured spectrum.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjTrivialization
open Stacks.AlgebraicGeometry.CoherenceCriteria
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.CartierTrace
open QHD.Numerical

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X Z : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {B : ICycle ι} {a b : ι → polyGrading K 1 1}

private def lineTrivialization (g : polyGrading K 1 1) (n : ℤ)
    (V : (pLine K).Opens) (hV : V ≤ Proj.basicOpen (polyGrading K 1) g.val) :
    Γ(pLine K,V) ≃ₗ[Γ(pLine K,V)] Γ(pLineTwist K n,V) := by
  have e : Γ(pLine K,V) ≃ₗ[Γ(pLine K,V)]
      Γ(pLineTwist K (n * ((1 : ℕ) : ℤ)),V) :=
    trivializingEquiv (polyGrading K 1) g.property n hV
  have hn : n * ((1 : ℕ) : ℤ) = n := by
    change n * (1 : ℤ) = n
    exact mul_one n
  exact Eq.mp (congrArg (fun k : ℤ =>
    Γ(pLine K,V) ≃ₗ[Γ(pLine K,V)] Γ(pLineTwist K k,V)) hn) e

/-- If a linear form were nonvanishing everywhere, it would also
trivialize O(-1) on the entire projective line. -/
theorem form_not_top (L : EmbeddedLine ρ f) (a : polyGrading K 1 1) :
    formOpen a ≠ ⊤ := by
  intro ha
  have h : L.patch ⊤ ≤ formOpen a := le_top.trans ha.ge
  let e : Γ(pLine K,L.patch ⊤) ≃ₗ[Γ(pLine K,L.patch ⊤)]
      Γ(pLineTwist K (-1),L.patch ⊤) :=
    lineTrivialization a (-1) (L.patch ⊤) h
  let F := L.push (-1)
  have he := (L.cohomology (-1) 0).toLinearEquiv
  letI : FiniteDimensional K (fieldH ρ f 0 F) :=
    ((p1H0Basis K (-1)).map he.symm).finiteDimensional_of_finite
  have hz : Module.finrank K (fieldH ρ f 0 F) = 0 :=
    he.finrank_eq.trans (p1_h0_finrank K (-1))
  have sub : Subsingleton (fieldH ρ f 0 F) := Module.finrank_zero_iff.mp hz
  have eq : e 1 = e 0 := by
    apply (atZero ρ f F).symm.injective
    exact sub.elim _ _
  let l : LineCoordinates.chart K 0 ≤ L.patch ⊤ := fun _ _ => Set.mem_univ _
  let φ := (pLine_evalRing K 0).comp (LineCoordinates.restrict K l)
  have ht := congrArg φ (e.injective eq)
  rw [map_one,map_zero] at ht
  exact one_ne_zero ht

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

/-- A closed subset of the special fibre missing at least one point
of every labelled line is finite. -/
theorem finite_in_fibre (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    {T : Set X} (ht : IsClosed T) (hf : T ⊆ f ⁻¹' {IsLocalRing.closedPoint A})
    (miss : ∀ i, ¬ ((E i).support : Set X) ⊆ T) : T.Finite := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : IsNoetherian X := {}
  let e : (closedFibre f : Type u) ≃ₜ (f ⁻¹' {IsLocalRing.closedPoint A} : Set X) :=
    f.fiberHomeo (IsLocalRing.closedPoint A)
  letI : NoetherianSpace (closedFibre f) :=
    (noetherianSpace_iff_of_homeomorph e).mpr (NoetherianSpace.set _)
  let W := (closedFibreι f) ⁻¹' T
  have hw : IsClosed W := ht.preimage (closedFibreι f).continuous
  have fin (i : ι) : (r.fibreSupport i ∩ W).Finite := by
    apply Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset r.closed
      ((r.fibreSupport_closed i).inter hw)
    intro C hC hc
    have le : C ⊆ r.fibreSupport i := fun x hx => (hc hx).1
    have eq : C = r.fibreSupport i :=
      Set.Subset.antisymm le (hC.2 (r.fibreSupport_component D i).1 le)
    apply miss i
    rw [← r.image_fibreSupport i,← eq]
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ W
    exact (hc hx).2
  apply ((Set.finite_iUnion fin).image (closedFibreι f)).subset
  intro x hx
  have hr : x ∈ Set.range (closedFibreι f) := by
    rw [f.range_fiberι]
    exact hf hx
  have hm : x ∈ ((∏ i,E i).support : Set X) := by
    rw [r.support]
    exact hf hx
  obtain ⟨i,hi⟩ := Pluri.member_of_product E x hm
  obtain ⟨p,rfl⟩ := hr
  exact ⟨p,Set.mem_iUnion.mpr ⟨i,hi,hx⟩,rfl⟩

/-- It is enough to rule out contractions on the closed fibre. The bad
locus is closed in the source, which is quasi-compact and T₀. -/
theorem finite_over_base (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (g : X ⟶ Z) [IsProper g] (p : Z ⟶ Spec (.of A)) (eq : g ≫ p = f)
    (miss : ∀ (x : X) (i : ι), ¬ ((E i).support : Set X) ⊆ g ⁻¹' {g x}) :
    IsFinite g := by
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  apply (IsFinite.iff_isProper_and_locallyQuasiFinite g).mpr
  refine ⟨inferInstance,(Scheme.Hom.quasiFiniteLocus_eq_top_iff g).mp ?_⟩
  apply top_le_iff.mp
  intro y _
  by_contra hy
  obtain ⟨x,hx,hcl⟩ := Stacks.SerreAffinenessCriterion.exists_isClosed_singleton_mem
    g.quasiFiniteLocus.isOpen.isClosed_compl ⟨y,hy⟩
  have hfx : f x = IsLocalRing.closedPoint A := by
    have cl : IsClosed ({f x} : Set (Spec (.of A))) := by
      rw [← Set.image_singleton]
      exact f.isClosedMap _ hcl
    have hs : IsLocalRing.closedPoint A ∈ closure ({f x} : Set (Spec (.of A))) :=
      specializes_iff_mem_closure.mp (IsLocalRing.specializes_closedPoint (f x))
    rw [cl.closure_eq] at hs
    exact (Set.mem_singleton_iff.mp hs).symm
  have hgx : IsClosed ({g x} : Set Z) := by
    rw [← Set.image_singleton]
    exact g.isClosedMap _ hcl
  have h_over : g ⁻¹' {g x} ⊆ f ⁻¹' {IsLocalRing.closedPoint A} := by
    intro w hw
    change g w = g x at hw
    change f w = IsLocalRing.closedPoint A
    rw [← hfx,← eq,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hw]
  have finite := finite_in_fibre r D (hgx.preimage g.continuous) h_over (miss x)
  letI : Finite (g.fiber (g x)) := (g.fiberHomeo (g x)).finite_iff.mpr finite
  haveI : LocallyOfFiniteType (g.fiberToSpecResidueField (g x)) :=
    MorphismProperty.pullback_snd (P := @LocallyOfFiniteType) _ _ inferInstance
  letI : JacobsonSpace (g.fiber (g x)) :=
    LocallyOfFiniteType.jacobsonSpace (g.fiberToSpecResidueField (g x))
  apply hx
  change g.QuasiFiniteAt x
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

theorem TracePair.affine (P : TracePair Y E B a b)
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M) (hb : 0 ≤ B) :
    IsAffineOpen (generatingOpen (LineIdeal E B) P.s) ∧
    IsAffineOpen (generatingOpen (LineIdeal E B) P.t) := by
  obtain ⟨inv,_⟩ := Pluri.ideal_class D B hb
  obtain ⟨g,p,eq,hg,U,V,hu,hv,hl,hr⟩ := projective_pair f inv P.s P.t P.covers
  letI : IsProper g := hg
  have miss (x : X) (i : ι) : ¬ ((E i).support : Set X) ⊆ g ⁻¹' {g x} := by
    intro h
    have all (W : (projectiveSpaceOver 1 (Spec (.of A))).Opens) (hw : g x ∈ W) :
        (Y i).j ⁻¹ᵁ (g ⁻¹ᵁ W) = ⊤ := by
      apply top_le_iff.mp
      intro q _
      have hq : (Y i).j q ∈ ((E i).support : Set X) := by
        rw [D.support_range i]
        exact ⟨q,rfl⟩
      change g ((Y i).j q) ∈ W
      rw [show g ((Y i).j q) = g x from h hq]
      exact hw
    have cov := P.covers
    rw [← hl,← hr] at cov
    have hx : g x ∈ U ∨ g x ∈ V := cov.ge (Set.mem_univ x)
    rcases hx with hx | hx
    · have htop := all U hx
      rw [hl,P.left i] at htop
      exact form_not_top (Y i) (a i) htop
    · have htop := all V hx
      rw [hr,P.right i] at htop
      exact form_not_top (Y i) (b i) htop
  letI : IsFinite g := finite_over_base r D g p eq miss
  rw [← hl,← hr]
  exact ⟨hu.preimage g,hv.preimage g⟩

theorem TracePair.affine_cover (P : TracePair Y E B a b)
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M) (hb : 0 ≤ B) :
    ∃ V : Cover X, (∀ i, (Y i).j ⁻¹ᵁ V.U = formOpen (a i)) ∧
      (∀ i, (Y i).j ⁻¹ᵁ V.V = formOpen (b i)) ∧
      ContainsCrossings E V.U ∧ ContainsCrossings E V.V := by
  obtain ⟨hl,hr⟩ := P.affine r D hb
  exact ⟨⟨_,_,hl,hr,P.covers⟩,P.left,P.right,P.first,P.second⟩

end QHD.StacksBridge.OpenCech.CartierTrace
