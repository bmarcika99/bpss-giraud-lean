import QHD.LocalFibre

/-! # Two necessary steps towards the embedding-dimension bound

Minimal generators of the closed point give generators of the Kähler
differentials over K. On the resolution, even the multidegree of the canonical
line cannot occur for an integral cycle on the exceptional components.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of A)}

/-- At a rational closed point the differentials of any generators of
the maximal ideal span the differential module, by Nakayama. -/
theorem differentials_span_of_generators [Algebra K A] [IsLocalRing A]
    [Algebra.EssFiniteType K A] (q : A →ₐ[K] K) {s : Set A}
    (hs : Submodule.span A s = IsLocalRing.maximalIdeal A) :
    Submodule.span A ((KaehlerDifferential.D K A) '' s) = ⊤ := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  let m := IsLocalRing.maximalIdeal A
  let D := KaehlerDifferential.D K A
  let P := Submodule.span A (D '' s)
  let T : Submodule A (KaehlerDifferential K A) := ⊤
  let Q := P ⊔ m • T
  have gen : ∀ a ∈ Submodule.span A s, D a ∈ Q := by
    intro a ha
    refine Submodule.span_induction (p := fun b _ => D b ∈ Q) ?_ ?_ ?_ ?_ ha
    · intro x hx
      exact (show P ≤ Q from le_sup_left) (Submodule.subset_span (s := D '' s) ⟨x,hx,rfl⟩)
    · rw [map_zero]
      exact Q.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact Q.add_mem hx hy
    · intro x y hy ih
      have hy' : y ∈ m := hs.le hy
      rw [smul_eq_mul,Derivation.leibniz]
      exact Q.add_mem (Q.smul_mem x ih) ((show m • T ≤ Q from le_sup_right)
        (Submodule.smul_mem_smul hy' (show D x ∈ T from Submodule.mem_top)))
  have h : T ≤ P ⊔ m • T := by
    apply (KaehlerDifferential.span_range_derivation K A).ge.trans
    rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    have hx : x - algebraMap K A (q x) ∈ Submodule.span A s := by
      rw [hs,← point_ideal_eq_maximal q]
      change q (x - algebraMap K A (q x)) = 0
      rw [map_sub,q.commutes]
      change q x - q x = 0
      exact sub_self _
    have dx := gen _ hx
    rw [map_sub,Derivation.map_algebraMap,sub_zero] at dx
    exact dx
  exact top_unique (Submodule.le_of_le_smul_of_le_jacobson
    (I := m) (N := P) (N' := T) (IsNoetherian.noetherian T)
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge h)

/-- The negation of the desired bound gives two exact generators.
The pair may have repetitions when fewer than two are needed. -/
theorem small_embedding_dimension_differentials [Algebra K A] [IsLocalRing A]
    [Algebra.EssFiniteType K A] (L : EmbeddedLine (algebraMap K A) f)
    (h : (IsLocalRing.maximalIdeal A).spanFinrank ≤ 2) :
    ∃ x y : A, Submodule.span A ({x,y} : Set A) = IsLocalRing.maximalIdeal A ∧
      Submodule.span A ({KaehlerDifferential.D K A x,KaehlerDifferential.D K A y} :
        Set (KaehlerDifferential K A)) = ⊤ := by
  classical
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  obtain ⟨s,hc,hs⟩ := (IsNoetherian.noetherian
    (IsLocalRing.maximalIdeal A)).exists_span_finset_card_eq_spanFinrank
  have pair : ∃ x y : A, Submodule.span A ({x,y} : Set A) = IsLocalRing.maximalIdeal A := by
    have le : s.card ≤ 2 := hc.le.trans h
    rw [← hs]
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with hz|ho|ht
    · rw [Finset.card_eq_zero.mp hz]
      exact ⟨0,0,by simp⟩
    · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp ho
      exact ⟨x,x,by simp [hx]⟩
    · obtain ⟨x,y,_,he⟩ := Finset.card_eq_two.mp ht
      exact ⟨x,y,by simp [he]⟩
  obtain ⟨x,y,hxy⟩ := pair
  refine ⟨x,y,hxy,?_⟩
  simpa only [Set.image_pair] using
    differentials_span_of_generators L.basePoint hxy

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- An integral solution of the canonical intersection equations would
give an integral, effective, nonzero anticanonical cycle. -/
theorem no_integral_canonical_degrees
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (rat : M.RationalNumerical) (W : ICycle ι) :
    ¬ ∀ i, M.irow W i = -M.entry i i + (-2) := by
  intro h
  have hz : M.IsAnticanonical (-castCycle W) := by
    intro i
    rw [M.row_neg,M.row_cast,h i]
    push_cast
    ring
  obtain ⟨hd,hs⟩ := abc_diagonal_bounds b a
  have hp := M.anticanonical_pos hz (M.cutConnected_of_connected (b.realized_connected a)) hd hs
  have hn : -castCycle W ≠ 0 := by
    obtain ⟨i,_⟩ := hs
    intro he
    have hi := hp i
    rw [he] at hi
    exact (lt_irrefl (0 : ℚ)) hi
  apply M.anticanonical_nonintegral hz rat (fun j => (hp j).le) hn
  exact ⟨-W,by funext j; simp [castCycle]⟩

/-- Adjunction excludes every signed exceptional representative of K_X. -/
theorem canonical_not_exceptional_of_projective_resolution
    [CharZero K] [Algebra K A] [IsLocalRing A] [Algebra.EssFiniteType K A]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (rat : M.RationalNumerical) :
    ∃ h : InvertibleLine (canonicalTwo (resolutionOver (algebraMap K A) f)),
      ∀ W : ICycle ι, X.picardClass _ h ≠ H.configuration.cycleClass W := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    resolution_cotangent_rank_two b a proj iso H rat
  let h := Tangent.canonical_inv (resolutionOver (algebraMap K A) f)
  refine ⟨h,?_⟩
  intro W he
  apply no_integral_canonical_degrees b a rat W
  intro i
  have e := H.configuration.canonical_degree h i
  rw [he,H.configuration.degree_cycleClass] at e
  exact e

end QHD.StacksBridge
