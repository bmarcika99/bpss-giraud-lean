import QHD.LocalFibre

/-! # Separating the disk calculation from the local smoothing argument

The global comparison forces the lifting quotient to vanish for a disk.
This part uses no parameter regularity or smoothness off the parameter.
For the contradiction it suffices to have a regular principal special
fibre and the denominator cover from the local deformation calculation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of A)} {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- Only an upper bound is needed. The vanishing of the global normal
sections and finiteness of tangent cohomology give finiteness for the
logarithmic kernel by exactness. -/
theorem TangentRestriction.h1_upper {ρ : K →+* A} {Y : ι → EmbeddedLine ρ f}
    {S T N : X.Modules} (D : TangentRestriction Y M S T N)
    (hd : ∀ i, M.entry i i ≤ -2) (ht : FiniteDimensional K (fieldH ρ f 1 T)) :
    (hDim ρ f 1 T : ℤ) ≤ hDim ρ f 1 S + ∑ i, (-M.entry i i - 1) := by
  obtain ⟨h₀,h₁,hn⟩ := D.normal_dimensions hd
  letI : Subsingleton (fieldH ρ f 0 N) := h₀
  letI : Finite (fieldH ρ f 0 N) := Finite.of_subsingleton
  letI : FiniteDimensional K (fieldH ρ f 1 N) := h₁
  letI : FiniteDimensional K (fieldH ρ f 1 T) := ht
  let C := ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero
  have he : C.ShortExact := D.seq.exactness
  letI : FiniteDimensional K (fieldH ρ f 1 S) := finite_middle (field_exact_right ρ f C he)
  have h : hDim ρ f 1 T ≤ hDim ρ f 1 S + hDim ρ f 1 N :=
    exact_dim_le (field_exact ρ f C he 1)
  rw [← hn]
  exact_mod_cast h

variable [CharZero K] [Algebra K A] [IsLocalRing A]
    {C : ι → EmbeddedLine (algebraMap K A) f}

/-- A numerical bound on ordinary tangent cohomology, independent of
the local deformation ring and of any choice of coordinates on it. -/
theorem tangent_h1_le_twice_card [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (ht : FiniteDimensional K (fieldH (algebraMap K A) f 1
      (tangentSheaf (resolutionOver (algebraMap K A) f)))) :
    (hDim (algebraMap K A) f 1 (tangentSheaf (resolutionOver (algebraMap K A) f)) : ℤ)
      ≤ 2 * (Fintype.card ι : ℤ) := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  have r := H.family proj iso
  letI : IsIntegral X := resolution_integral_cartier b a r H.configuration
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    resolution_cotangent_rank_two b a proj iso H rat
  obtain ⟨Y,V,⟨D⟩⟩ := exists_resolution_charts_cartier b a r H.configuration rat
  let G := PluricanonicalGeometry.of_resolution b a D nodes
    ((resolution_rational_iff_cartier r H.configuration).mp rat)
  have bound := G.bound r b a
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
    Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  have h := (D.ambient.equations G.snc).presentation.restriction.h1_upper
    (abc_diagonal_bounds b a).1 ht
  change (hDim (algebraMap K A) f 1 (tangentSheaf (resolutionOver (algebraMap K A) f)) : ℤ)
    ≤ hDim (algebraMap K A) f 1 G.logSheaf + ∑ i, (-M.entry i i - 1) at h
  rw [normal_sum M] at h
  omega

variable {B : Type u} [CommRing B] [Algebra K B] {π : B →ₐ[K] A} {t : B}
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

/-- Every derivation lifts vertically under the disk hypothesis. In
particular, no assumptions about the generic local fibre occur here. -/
theorem lifting_quotient_zero_of_disk [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    {onto : Function.Surjective π}
    (U : FamilyComparison onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : Subsingleton (liftingQuotient π t) := by
  have ht := tangent_h1_le_twice_card b a proj iso H nodes rat
    (U.lerayT.euler Z₀.finiteT Z.finiteT).1
  letI : FiniteDimensional K (liftingQuotient π t) := U.tangent_jump.1
  have eq := U.lifting_with_genus disk.finite (disk.2 4 (by decide))
  rw [disk.euler] at eq
  have hz : Module.finrank K (liftingQuotient π t) = 0 := by omega
  exact Module.finrank_zero_iff.mp hz

/-- A disk would force a two-generator maximal ideal on the special
fibre. No singularity hypothesis is used in this implication. -/
theorem disk_forces_small_embedding_dimension [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : SpecialFibre π t)
    (cover : SmoothCover K t)
    (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) :
    (IsLocalRing.maximalIdeal A).spanFinrank ≤ 2 := by
  by_contra! h
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  have rat := (M.rational_iff_runLaufer hc test).mpr rfl
  have hz := lifting_quotient_zero_of_disk b a proj iso H nodes rat U disk
  let q := (C i).basePoint
  have he : 3 ≤ Module.finrank K (Point.ideal q).Cotangent := by
    rw [cotangent_finrank_of_point q]
    omega
  letI : Nontrivial (liftingQuotient π t) := P.nontrivial_of_cover (Point.singularFrame q he) cover
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (liftingQuotient π t)
  exact hxy (hz.elim x y)

/-- This version uses only the regular principal fibre and a smooth
cover off t. Essential finite type is needed only for the special ring. -/
theorem no_qhd_fundamental_cycle_of_smooth_cover [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : SpecialFibre π t) (sing : 3 ≤ (IsLocalRing.maximalIdeal A).spanFinrank)
    (cover : SmoothCover K t)
    (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  have le := disk_forces_small_embedding_dimension b a proj iso H nodes i steps test P cover U disk
  omega

end QHD.StacksBridge
