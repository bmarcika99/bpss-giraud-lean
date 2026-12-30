import QHD.StacksBridge.GeneratingLocus
import QHD.GoodCharacteristic.EnoughScalars

/-! # Two generating opens with full prescribed line traces

Both global sections belong to the same invertible ideal. Their generating
opens cover X. Each inverse image is an affine open on the projective line.
Affineness of the ambient opens is a separate assertion.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.CoherenceCriteria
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
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

theorem affine_form (a : polyGrading K 1 1) : IsAffineOpen (formOpen a) := by
  unfold formOpen
  rw [← Proj.opensRange_awayι (polyGrading K 1) a.val a.property Nat.one_pos]
  exact isAffineOpen_opensRange _

/-- The pencil X₁ − c X₀ is enough, even when infinity is a crossing. -/
def pencil (c : K) : polyGrading K 1 1 :=
  ⟨MvPolynomial.X 1 - c • MvPolynomial.X 0,
    (polyGrading K 1 1).sub_mem (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 1)
      ((polyGrading K 1 1).smul_mem c (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 0))⟩

theorem pencil_covers {c d : K} (ne : c ≠ d) (p : pLine K) :
    p ∈ formOpen (pencil c) ∨ p ∈ formOpen (pencil d) := by
  classical
  by_contra bad
  let pt : ProjectiveSpectrum.top (polyGrading K 1) := p
  let I := pt.asHomogeneousIdeal.toIdeal
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  have hc : y - c • x ∈ I := by
    by_contra h
    exact bad (Or.inl h)
  have hd : y - d • x ∈ I := by
    by_contra h
    exact bad (Or.inr h)
  have scale (a : K) (z : MvPolynomial (Fin 2) K) (hz : z ∈ I) : a • z ∈ I := by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ hz
  have h : (c - d) • x ∈ I := by
    rw [sub_smul,show c • x - d • x = (y - d • x) - (y - c • x) by abel]
    exact I.sub_mem hd hc
  have hx : x ∈ I := by
    have e := scale (c-d)⁻¹ _ h
    rwa [← mul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_smul] at e
  have hy : y ∈ I := by
    simpa only [sub_add_cancel] using I.add_mem hc (scale c _ hx)
  have cov : (⨆ k : Fin 2, LineCoordinates.chart K k) = ⊤ :=
    Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K 1
  have hp : p ∈ (⨆ k : Fin 2, LineCoordinates.chart K k) := cov.ge (Set.mem_univ _)
  obtain ⟨k,hk⟩ := Opens.mem_iSup.mp hp
  fin_cases k
  · exact hk hx
  · exact hk hy

theorem pencil_pair [Infinite K] (L : EmbeddedLine ρ f) {S : Set X} (hs : S.Finite) :
    ∃ c d : K, c ≠ d ∧
      (∀ p : pLine K, L.j p ∈ S → p ∈ formOpen (pencil c)) ∧
      (∀ p : pLine K, L.j p ∈ S → p ∈ formOpen (pencil d)) := by
  classical
  letI : IsClosedImmersion L.j := L.closed
  let T := L.j ⁻¹' S
  have ht : T.Finite := hs.preimage L.j.isClosedEmbedding.injective.injOn
  letI : Fintype T := ht.fintype
  let avoid (p : T) : Set K := {c | p.val ∉ formOpen (pencil c)}
  have hp (p : T) : (avoid p).Subsingleton := by
    intro c hc d hd
    by_contra ne
    exact (pencil_covers ne p.val).elim hc hd
  have hf : (⋃ p : T, avoid p).Finite := Set.finite_iUnion (fun p => (hp p).finite)
  have ok (c : K) (hc : c ∉ ⋃ p : T, avoid p) (p : pLine K) (h : L.j p ∈ S) :
      p ∈ formOpen (pencil c) := by
    by_contra hn
    exact hc (Set.mem_iUnion.mpr ⟨⟨p,h⟩,hn⟩)
  obtain ⟨c,hc⟩ := hf.exists_notMem
  obtain ⟨d,hd⟩ := (hf.insert c).exists_notMem
  exact ⟨c,d,fun e => hd (Or.inl e.symm),ok c hc,ok d (fun h => hd (Or.inr h))⟩

/-- Finite scalar avoidance suffices for the two omitted points. -/
theorem pencil_pair_of_enoughScalars {n : ℕ}
    (many : QHD.GoodCharacteristic.EnoughScalars K (n+1))
    (L : EmbeddedLine ρ f) {S : Set X} (hs : S.Finite)
    (hcard : hs.toFinset.card ≤ n) :
    ∃ c d : K, c ≠ d ∧
      (∀ p : pLine K, L.j p ∈ S → p ∈ formOpen (pencil c)) ∧
      (∀ p : pLine K, L.j p ∈ S → p ∈ formOpen (pencil d)) := by
  classical
  letI : IsClosedImmersion L.j := L.closed
  let T := L.j ⁻¹' S
  have ht : T.Finite := hs.preimage L.j.isClosedEmbedding.injective.injOn
  letI : Fintype T := ht.fintype
  letI : Fintype S := hs.fintype
  let inclusion : T → S := fun p => ⟨L.j p.val,p.property⟩
  have hinj : Function.Injective inclusion := by
    intro p q he
    apply Subtype.ext
    exact L.j.isClosedEmbedding.injective (congrArg Subtype.val he)
  have hT : Fintype.card T ≤ n := (Fintype.card_le_of_injective inclusion hinj).trans
    (by simpa only [Set.Finite.card_toFinset] using hcard)
  have one (p : T) : ∃ a : K, ∀ b : K, p.val ∉ formOpen (pencil b) → b = a := by
    by_cases h : ∃ a : K, p.val ∉ formOpen (pencil a)
    · obtain ⟨a,ha⟩ := h
      refine ⟨a,fun b hb => ?_⟩
      by_contra ne
      exact (pencil_covers ne p.val).elim hb ha
    · exact ⟨0,fun b hb => (h ⟨b,hb⟩).elim⟩
  choose a ha using one
  let bad : Finset K := Finset.univ.image a
  have hbad : bad.card ≤ n := (Finset.card_image_le).trans
    (by simpa only [Finset.card_univ] using hT)
  have ok (c : K) (hc : c ∉ bad) (p : pLine K) (hp : L.j p ∈ S) :
      p ∈ formOpen (pencil c) := by
    by_contra hn
    exact hc (Finset.mem_image.mpr ⟨⟨p,hp⟩,Finset.mem_univ _,(ha ⟨p,hp⟩ c hn).symm⟩)
  obtain ⟨c,hc⟩ := many bad (by omega)
  obtain ⟨d,hd⟩ := many (insert c bad) (by
    have := Finset.card_insert_le c bad
    omega)
  refine ⟨c,d,?_,ok c hc,ok d (fun h => hd (Finset.mem_insert_of_mem h))⟩
  intro he
  subst d
  exact hd (Finset.mem_insert_self c bad)

/-- This records the actual sections, with no affineness assertion on X. -/
structure TracePair (Y : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData)
    (B : ICycle ι) (a b : ι → polyGrading K 1 1) where
  s : Γ(LineIdeal E B,⊤)
  t : Γ(LineIdeal E B,⊤)
  left : ∀ i, (Y i).j ⁻¹ᵁ generatingOpen (LineIdeal E B) s = formOpen (a i)
  right : ∀ i, (Y i).j ⁻¹ᵁ generatingOpen (LineIdeal E B) t = formOpen (b i)
  first : ContainsCrossings E (generatingOpen (LineIdeal E B) s)
  second : ContainsCrossings E (generatingOpen (LineIdeal E B) t)
  covers : generatingOpen (LineIdeal E B) s ⊔ generatingOpen (LineIdeal E B) t = ⊤

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

theorem trace_pair [Nonempty ι] (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical)
    {B : ICycle ι} (hb : 0 ≤ B) (hd : ∀ i, 0 < -M.irow B i)
    (ht : ∀ i, M.irow (B + uniformCycle ι 1) i ≤ 0)
    (a b : ι → polyGrading K 1 1)
    (ha : ∀ i (p : pLine K), (Y i).j p ∈ crossingLocus E → p ∈ formOpen (a i))
    (hb' : ∀ i (p : pLine K), (Y i).j p ∈ crossingLocus E → p ∈ formOpen (b i))
    (cover : ∀ i (p : pLine K), p ∈ formOpen (a i) ∨ p ∈ formOpen (b i)) :
    Nonempty (TracePair Y E B a b) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨s,hs⟩ := prescribed_traces r D neg conn rat hb hd ht a ha
  obtain ⟨t,ht'⟩ := prescribed_traces r D neg conn rat hb hd ht b hb'
  have cross (U : X.Opens) (g : ι → polyGrading K 1 1)
      (hg : ∀ i (p : pLine K), (Y i).j p ∈ crossingLocus E → p ∈ formOpen (g i))
      (eq : ∀ i, (Y i).j ⁻¹ᵁ U = formOpen (g i)) : ContainsCrossings E U := by
    intro i j ne x hi hj
    have h : x ∈ crossingLocus E := ⟨i,j,ne,hi,hj⟩
    change x ∈ ((E i).support : Set X) at hi
    rw [D.support_range i] at hi
    obtain ⟨p,rfl⟩ := hi
    change p ∈ (Y i).j ⁻¹ᵁ U
    rw [eq]
    exact hg i p h
  refine ⟨⟨s,t,hs,ht',cross _ a ha hs,cross _ b hb' ht',?_⟩⟩
  let U := generatingOpen (LineIdeal E B) s
  let V := generatingOpen (LineIdeal E B) t
  rw [eq_top_iff]
  intro x _
  obtain ⟨y,i,hxy,hi⟩ := specializes_to_component r x
  apply hxy.mem_open (U ⊔ V).isOpen
  change y ∈ ((E i).support : Set X) at hi
  rw [D.support_range i] at hi
  obtain ⟨p,rfl⟩ := hi
  change p ∈ (Y i).j ⁻¹ᵁ generatingOpen (LineIdeal E B) s ∨
    p ∈ (Y i).j ⁻¹ᵁ generatingOpen (LineIdeal E B) t
  rw [hs,ht']
  exact cover i p

/-- One can demand an arbitrarily high degree on every exceptional
component. In particular neither section has a degree-zero restriction. -/
theorem exists_trace_cover [Nonempty ι] [Infinite K] (r : ExceptionalFamily f E)
    (D : CartierConfiguration Y E M) (neg : ∀ i, M.entry i i ≤ -2)
    (conn : M.CutConnected) (rat : M.RationalNumerical) (n : ℕ) :
    ∃ B : ICycle ι, 0 ≤ B ∧ (∀ i, (n : ℤ) < -M.irow B i) ∧
      ∃ c d : ι → K, (∀ i, c i ≠ d i) ∧
        Nonempty (TracePair Y E B (fun i => pencil (c i)) (fun i => pencil (d i))) := by
  obtain ⟨B,hb,hd,ht⟩ := exists_trace_cycle M (uniformCycle ι 1) n
  choose c d ne hc hd' using fun i => pencil_pair (Y i) (r.finite_crossingLocus D neg)
  exact ⟨B,hb,hd,c,d,ne,trace_pair r D neg conn rat hb
    (fun i => by have := hd i; omega) ht _ _ hc hd' (fun i => pencil_covers (ne i))⟩

/-- The finite-field version excludes only a graph-bounded number of
pencil parameters. Simple intersections supply the uniform point count. -/
theorem exists_trace_cover_of_enoughScalars [Nonempty ι]
    (many : QHD.GoodCharacteristic.EnoughScalars K ((Fintype.card ι)^2+1))
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) (n : ℕ) :
    ∃ B : ICycle ι, 0 ≤ B ∧ (∀ i, (n : ℤ) < -M.irow B i) ∧
      ∃ c d : ι → K, (∀ i, c i ≠ d i) ∧
        Nonempty (TracePair Y E B (fun i => pencil (c i)) (fun i => pencil (d i))) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨B,hb,hd,ht⟩ := exists_trace_cycle M (uniformCycle ι 1) n
  have hcard := IntrinsicIntersection.crossing_card_le r D neg simple
  choose c d ne hc hd' using fun i => pencil_pair_of_enoughScalars many (Y i)
    (r.finite_crossingLocus D neg) hcard
  exact ⟨B,hb,hd,c,d,ne,trace_pair r D neg conn rat hb
    (fun i => by have := hd i; omega) ht _ _ hc hd' (fun i => pencil_covers (ne i))⟩

end QHD.StacksBridge.OpenCech.CartierTrace
