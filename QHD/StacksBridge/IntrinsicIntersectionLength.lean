import QHD.StacksBridge.IntrinsicIntersectionSequence
import QHD.StacksBridge.SectionsAtZero
import QHD.Algebra.ForestGenerators

/-! # Intersection length before standard charts

The actual quotient by the SUM of the ideal sheaves has Euler
characteristic equal to the intersection matrix entry. Its first
cohomology vanishes, so this is its dimension of global sections.
For a chart containing the support, restriction preserves that dimension.
In particular entries 0 and 1 give precisely the incidence algebra
needed for the forest, without constructing LineOpens first.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v
namespace QHD.StacksBridge.IntrinsicIntersection
open QHD.Numerical QHD.Geometry OpenCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {X : Scheme.{u}} {K A : Type u} [Field K] [CommRing A]
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

/-- The projective-line cohomology in every degree needed here. -/
theorem line_dimensions {F : X.Modules} (L : EmbeddedLine ρ f) (d : ℤ)
    (a : F ≅ L.push d) : finite01 ρ f F ∧
      (hDim ρ f 0 F : ℤ) = max 0 (d+1) ∧
      (hDim ρ f 1 F : ℤ) = max 0 (-d-1) ∧
      Subsingleton (fieldH ρ f 2 F) := by
  let e₀ := (fieldEquiv ρ f 0 a).trans (L.cohomology d 0).toLinearEquiv
  let e₁ := (fieldEquiv ρ f 1 a).trans (L.cohomology d 1).toLinearEquiv
  let e₂ := (fieldEquiv ρ f 2 a).trans (L.cohomology d 2).toLinearEquiv
  refine ⟨⟨((p1H0Basis K d).map e₀.symm).finiteDimensional_of_finite,
    ((p1H1Basis K d).map e₁.symm).finiteDimensional_of_finite⟩,?_,?_,?_⟩
  · unfold hDim
    rw [e₀.finrank_eq]
    exact (p1_dimensions K d).1
  · unfold hDim
    rw [e₁.finrank_eq]
    exact (p1_dimensions K d).2
  · have hz : Subsingleton (P1Coh K d 2) :=
      ModuleCat.subsingleton_of_isZero (p1_higher_isZero K d 0)
    exact ⟨fun x y => e₂.injective (hz.elim _ _)⟩

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    [IsLocalRing A] [hcoh : (structureModule X).IsCoherent]

include hcoh in
/-- The intersection length is the off-diagonal entry, with no
assumption that this length is at most one. -/
theorem length_eq (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) (V : Cover X) :
    finite01 ρ f (target (E i) (E j)) ∧
      (hDim ρ f 0 (target (E i) (E j)) : ℤ) = M.entry i j ∧
      Subsingleton (fieldH ρ f 1 (target (E i) (E j))) := by
  let L := source (E i) (E j)
  let B := middle (E i)
  let Q := target (E i) (E j)
  obtain ⟨a⟩ := source_iso D i j
  obtain ⟨b⟩ := middle_iso D i
  obtain ⟨fa,ha₀,ha₁,ha₂⟩ := line_dimensions (Y i) (-M.entry i j) a
  obtain ⟨fb,hb₀,hb₁,hb₂⟩ := line_dimensions (Y i) 0 b
  obtain ⟨s⟩ := short_exact r D neg ne V
  let T := ShortComplex.mk s.normal s.tangent s.zero
  have ht : T.ShortExact := s.exactness
  have surj := field_surjective ρ f T ht 1 ha₂
  letI : FiniteDimensional K (fieldH ρ f 1 B) := fb.2
  have hb1Z : (hDim ρ f 1 B : ℤ) = 0 := by simpa using hb₁
  have hb1 : hDim ρ f 1 B = 0 := by exact_mod_cast hb1Z
  have bz : Subsingleton (fieldH ρ f 1 B) := Module.finrank_zero_iff.mp hb1
  have qz : Subsingleton (fieldH ρ f 1 Q) := by
    constructor
    intro x y
    obtain ⟨a,ha⟩ := surj x
    obtain ⟨b,hb⟩ := surj y
    rw [← ha,← hb,bz.elim a b]
  letI : Subsingleton (fieldH ρ f 1 Q) := qz
  letI : Finite (fieldH ρ f 1 Q) := Finite.of_subsingleton
  letI : FiniteDimensional K (fieldH ρ f 0 B) := fb.1
  letI : FiniteDimensional K (fieldH ρ f 1 L) := fa.2
  have fq₀ : FiniteDimensional K (fieldH ρ f 0 Q) :=
    finite_middle (field_exact_left ρ f T ht)
  have fq : finite01 ρ f Q := ⟨fq₀,inferInstance⟩
  have eq := (field_dimensions ρ f T ht fa fb fq surj).1
  change fieldEuler ρ f B = fieldEuler ρ f L + fieldEuler ρ f Q at eq
  have hq₁ : hDim ρ f 1 Q = 0 := Module.finrank_zero_iff.mpr qz
  unfold fieldEuler at eq
  have hm := M.offdiag i j ne
  have hB : (hDim ρ f 0 B : ℤ) - hDim ρ f 1 B = 1 := by
    rw [hb₀,hb₁]
    norm_num
  have hL : (hDim ρ f 0 L : ℤ) - hDim ρ f 1 L = 1 - M.entry i j := by
    rw [ha₀,ha₁]
    by_cases h : M.entry i j ≤ 1
    · rw [max_eq_right (by omega : 0 ≤ -M.entry i j + 1),
        max_eq_left (by omega : - -M.entry i j - 1 ≤ 0)]
      omega
    · rw [max_eq_left (by omega : -M.entry i j + 1 ≤ 0),
        max_eq_right (by omega : 0 ≤ - -M.entry i j - 1)]
      omega
  have hQ1 : (hDim ρ f 1 Q : ℤ) = 0 := by exact_mod_cast hq₁
  rw [hB,hL,hQ1] at eq
  refine ⟨fq,?_,qz⟩
  change (hDim ρ f 0 Q : ℤ) = M.entry i j
  omega

include hcoh in
/-- Affine sections of the quotient vanish off the ideal support. -/
private theorem affine_zero_away (I : X.IdealSheafData) (U : X.affineOpens)
    (hU : U.val ≤ Stacks.LocalCohomology.idealComplement I)
    (x : Γ(middle I,U.val)) : x = 0 := by
  let F := structureModule X
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  obtain ⟨t,rfl⟩ := quotient_onto I F U x
  obtain ⟨s,hs⟩ := (Stacks.AlgebraicGeometry.IdealPowerComparison.bijective_idealPowerMultiple_ι_app
    I 1 F hU).2 t
  exact (quotient_zero I U t).mpr ((ideal_value I U t).mp ⟨s,hs⟩)

include hcoh in
/-- This local zero assertion extends to every open by the sheaf
condition. The ambient cover in this proof need not have line traces. -/
theorem zero_away (V : Cover X) (I : X.IdealSheafData) (W : X.Opens)
    (hW : W ≤ Stacks.LocalCohomology.idealComplement I) (x : Γ(middle I,W)) : x = 0 := by
  apply TopCat.Presheaf.IsSheaf.section_ext (middle I).isSheaf
  intro p hp
  have hm : p ∈ V.U ∨ p ∈ V.V := by
    change p ∈ V.U ⊔ V.V
    rw [V.covers]
    trivial
  rcases hm with h | h
  · obtain ⟨a,ha,hpa⟩ := V.affineU.exists_basicOpen_le (⟨p,hp⟩ : W) h
    refine ⟨X.basicOpen a,ha,hpa,?_⟩
    change res (middle I) ha x = res (middle I) ha 0
    rw [map_zero]
    have haW : (X.affineBasicOpen (U := ⟨V.U,V.affineU⟩) a).val ≤ Stacks.LocalCohomology.idealComplement I := by
      change X.basicOpen a ≤ Stacks.LocalCohomology.idealComplement I
      exact ha.trans hW
    exact affine_zero_away I (X.affineBasicOpen (U := ⟨V.U,V.affineU⟩) a) haW _
  · obtain ⟨a,ha,hpa⟩ := V.affineV.exists_basicOpen_le (⟨p,hp⟩ : W) h
    refine ⟨X.basicOpen a,ha,hpa,?_⟩
    change res (middle I) ha x = res (middle I) ha 0
    rw [map_zero]
    have haW : (X.affineBasicOpen (U := ⟨V.V,V.affineV⟩) a).val ≤ Stacks.LocalCohomology.idealComplement I := by
      change X.basicOpen a ≤ Stacks.LocalCohomology.idealComplement I
      exact ha.trans hW
    exact affine_zero_away I (X.affineBasicOpen (U := ⟨V.V,V.affineV⟩) a) haW _

include hcoh in
/-- Restricting to any open containing the actual support loses no
sections, including nilpotent sections of the intersection. -/
theorem restriction_bijective (V : Cover X) (I : X.IdealSheafData) (U : X.Opens)
    (hU : (I.support : Set X) ⊆ (U : Set X)) :
    Function.Bijective (atOpen ρ f (middle I) U) := by
  let W := Stacks.LocalCohomology.idealComplement I
  have hc : U ⊔ W = ⊤ := by
    apply top_unique
    intro p _
    change p ∈ U ∨ p ∈ W
    by_cases h : p ∈ U
    · exact Or.inl h
    · exact Or.inr (show p ∉ I.support from fun hs => h (hU hs))
  constructor
  · intro x y h
    apply (atZero ρ f (middle I)).injective
    apply unique (middle I) hc _ _ h
    exact (zero_away V I W le_rfl _).trans (zero_away V I W le_rfl _).symm
  · intro x
    have he : res (middle I) (inf_le_left : U ⊓ W ≤ U) x =
        res (middle I) (inf_le_right : U ⊓ W ≤ W) 0 :=
      (zero_away V I (U ⊓ W) inf_le_right _).trans
        (zero_away V I (U ⊓ W) inf_le_right _).symm
    obtain ⟨z,hz,_⟩ := glue (middle I) hc x 0 he
    refine ⟨(atZero ρ f (middle I)).symm z,?_⟩
    change res (middle I) (le_top : U ≤ ⊤) (atZero ρ f (middle I)
      ((atZero ρ f (middle I)).symm z)) = x
    rw [LinearEquiv.apply_symm_apply]
    exact hz

include hcoh in
/-- The actual ring quotient on any affine retaining the intersection
has its intersection number as K-dimension (via its module of sections). -/
theorem affine_length (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) (V : Cover X)
    (U : X.affineOpens) (hU : ContainsCrossings E U.val) :
    FiniteDimensional K (fieldSections ρ f (target (E i) (E j)) U.val) ∧
      (Module.finrank K (fieldSections ρ f (target (E i) (E j)) U.val) : ℤ) = M.entry i j := by
  let I := E i ⊔ E j
  have hs : (I.support : Set X) ⊆ (U.val : Set X) := by
    intro x hx
    change x ∈ (E i ⊔ E j).support at hx
    rw [Scheme.IdealSheafData.support_sup] at hx
    exact hU i j ne x hx.1 hx.2
  let e := LinearEquiv.ofBijective (atOpen ρ f (middle I) U.val)
    (restriction_bijective (ρ := ρ) (f := f) V I U.val hs)
  obtain ⟨hf,hd,hz⟩ := length_eq r D neg ne V
  letI : FiniteDimensional K (fieldH ρ f 0 (middle I)) := hf.1
  refine ⟨Module.Finite.equiv e,?_⟩
  change (Module.finrank K (fieldSections ρ f (middle I) U.val) : ℤ) = M.entry i j
  rw [← e.finrank_eq]
  exact hd

include hcoh in
/-- In dimension one, every element of the affine quotient is a scalar
multiple of the image of 1. This is scheme-theoretic, not just a point count. -/
theorem scalar_quotient (I : X.IdealSheafData) (U : X.affineOpens)
    (hf : FiniteDimensional K (fieldSections ρ f (middle I) U.val))
    (hd : Module.finrank K (fieldSections ρ f (middle I) U.val) = 1) :
    ∀ t : Γ(X,U.val), ∃ c : K,
      t - scalars X U.val (baseRingHom A f (ρ c)) ∈ I.ideal U := by
  let F := structureModule X
  let Q := fieldSections ρ f (middle I) U.val
  letI : FiniteDimensional K Q := hf
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  letI : Algebra K Γ(X,U.val) := sectionAlgebra ρ f U.val
  let π : fieldSections ρ f F U.val →ₗ[K] Q :=
    sectionMap ρ f U.val (quotientπ I F)
  let one : fieldSections ρ f F U.val := (1 : Γ(X,U.val))
  let z : Q := π one
  have nz : z ≠ 0 := by
    intro h
    have hz0 : (quotientπ I F).app U.val (1 : Γ(X,U.val)) = 0 := by
      change π one = 0 at h
      change (quotientπ I F).app U.val (1 : Γ(X,U.val)) = 0 at h
      exact h
    have ht : I.ideal U = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr ((quotient_zero I U (1 : Γ(X,U.val))).mp hz0)
    have hz : Subsingleton Q := by
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := quotient_onto I F U x
      obtain ⟨b,rfl⟩ := quotient_onto I F U y
      have ha := (quotient_zero I U a).mpr (by rw [ht]; exact Submodule.mem_top)
      have hb := (quotient_zero I U b).mpr (by rw [ht]; exact Submodule.mem_top)
      exact ha.trans hb.symm
    have hdim : Module.finrank K Q = 0 := Module.finrank_zero_iff.mpr hz
    exact (Nat.one_ne_zero (hd.symm.trans hdim))
  let l : K →ₗ[K] Q := LinearMap.toSpanSingleton K Q z
  have inj : Function.Injective l := by
    intro a b h
    have he : (a-b) • z = 0 := by
      change a • z = b • z at h
      rw [sub_smul,h,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right nz)
  have onto : Function.Surjective l := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [range_dim_of_injective l inj,hd]
    simp
  intro t
  obtain ⟨c,hc⟩ := onto ((quotientπ I F).app U.val t)
  change c • z = (quotientπ I F).app U.val t at hc
  have hbase : OverBase ρ f U.val := sectionAlgebra_overBase ρ f U.val
  have hscalar : (scalars X U.val (baseRingHom A f (ρ c)) :
      fieldSections ρ f F U.val) = c • one := by
    change scalars X U.val (baseRingHom A f (ρ c)) = c • (1 : Γ(X,U.val))
    simpa [Algebra.smul_def] using hbase c
  have hconst : (quotientπ I F).app U.val
      (scalars X U.val (baseRingHom A f (ρ c))) = c • z := by
    change π (scalars X U.val (baseRingHom A f (ρ c))) = c • π one
    rw [hscalar,map_smul]
  refine ⟨c,(quotient_zero I U (t - scalars X U.val (baseRingHom A f (ρ c)))).mp ?_⟩
  change (quotientπ I F).app U.val
    (t - scalars X U.val (baseRingHom A f (ρ c))) = 0
  rw [map_sub,hc.symm,hconst,sub_self]

include hcoh in
/-- Intrinsic incidence on an arbitrary affine that retains all crossings.
No standard traces, principal equations, or SNC enter the statement. -/
theorem affine_intersections (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (V : Cover X) (U : X.affineOpens) (hU : ContainsCrossings E U.val) :
    QHD.Algebra.ScalarIntersections (adj := M.Adjacent)
      ((scalars X U.val).comp ((baseRingHom A f).comp ρ)) (fun i => (E i).ideal U) := by
  constructor
  · intro i j ne no
    obtain ⟨hf,hd⟩ := affine_length r D neg ne V U hU
    have hm : M.entry i j = 0 := by
      have h := M.offdiag i j ne
      have h' : ¬ 0 < M.entry i j := fun e => no ⟨ne,e⟩
      omega
    letI : FiniteDimensional K (fieldSections ρ f (target (E i) (E j)) U.val) := hf
    have hdim : Module.finrank K (fieldSections ρ f (target (E i) (E j)) U.val) = 0 := by
      have hdimZ : (Module.finrank K
          (fieldSections ρ f (target (E i) (E j)) U.val) : ℤ) = 0 := by
        rw [hd,hm]
      exact_mod_cast hdimZ
    have hz : Subsingleton (fieldSections ρ f (target (E i) (E j)) U.val) :=
      Module.finrank_zero_iff.mp hdim
    change (E i ⊔ E j).ideal U = ⊤
    exact (Ideal.eq_top_iff_one _).mpr ((quotient_zero (E i ⊔ E j) U 1).mp (hz.elim _ _))
  · intro i j edge t
    obtain ⟨hf,hd⟩ := affine_length r D neg edge.1 V U hU
    have hm : M.entry i j = 1 := by
      simpa only [Intersection.offWeight,if_neg edge.1] using simple i j edge
    have hd1 : Module.finrank K
        (fieldSections ρ f (target (E i) (E j)) U.val) = 1 := by
      have hdZ : (Module.finrank K
          (fieldSections ρ f (target (E i) (E j)) U.val) : ℤ) = 1 := by
        rw [hd,hm]
      exact_mod_cast hdZ
    exact scalar_quotient (ρ := ρ) (f := f) (E i ⊔ E j) U hf hd1 t

include hcoh in
/-- In particular, nonedges are globally disjoint, not merely disjoint
on a particular affine. -/
theorem disjoint_off_edges (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (V : Cover X) (U : X.affineOpens) (hU : ContainsCrossings E U.val) :
    Forest.DisjointOffEdges E M := by
  intro i j ne no
  by_contra meet
  exact (hU.proper ne meet) ((affine_intersections r D neg simple V U hU).nonedge i j ne no)

include hcoh in
/-- A simple edge has at most one geometric intersection point. The
scalar quotient identifies any two primes containing its ideal. -/
theorem intersection_subsingleton [IsNoetherianRing A] [IsProper f] (r : ExceptionalFamily f E)
    (D : CartierConfiguration Y E M) (neg : ∀ i, M.entry i i ≤ -2)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    {i j : ι} (ne : i ≠ j) :
    (((E i).support : Set X) ∩ ((E j).support : Set X)).Subsingleton := by
  obtain ⟨V,hV,_⟩ := r.exists_cover_containing_crossings D neg
  let U : X.affineOpens := ⟨V.U,V.affineU⟩
  have inc := affine_intersections r D neg simple V U hV
  intro x hx y hy
  let x' : U.val := ⟨x,hV i j ne x hx.1 hx.2⟩
  let y' : U.val := ⟨y,hV i j ne y hy.1 hy.2⟩
  let I := (E i).ideal U ⊔ (E j).ideal U
  let σ : K →+* Γ(X,U.val) :=
    (scalars X U.val).comp ((baseRingHom A f).comp ρ)
  have hpx : I ≤ (U.property.primeIdealOf x').asIdeal :=
    sup_le ((CodimOne.support_iff (E i) U x').mp hx.1)
      ((CodimOne.support_iff (E j) U x').mp hx.2)
  have hpy : I ≤ (U.property.primeIdealOf y').asIdeal :=
    sup_le ((CodimOne.support_iff (E i) U y').mp hy.1)
      ((CodimOne.support_iff (E j) U y').mp hy.2)
  have edge : M.Adjacent i j := by
    by_contra hn
    have ht : I = ⊤ := inc.nonedge i j ne hn
    exact (U.property.primeIdealOf x').isPrime.ne_top
      (top_le_iff.mp (ht ▸ hpx))
  have eq (p : PrimeSpectrum Γ(X,U.val)) (hp : I ≤ p.asIdeal) : p.asIdeal = I := by
    apply le_antisymm ?_ hp
    intro t ht
    obtain ⟨c,hc⟩ := inc.edge i j edge t
    have hs : σ c ∈ p.asIdeal := by
      have h := p.asIdeal.sub_mem ht (hp hc)
      simpa only [sub_sub_cancel] using h
    have hz : c = 0 := by
      by_contra hn
      have h := p.asIdeal.mul_mem_left (σ c⁻¹) hs
      rw [← map_mul,inv_mul_cancel₀ hn,map_one] at h
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
    simpa only [hz,map_zero,sub_zero] using hc
  have he : U.property.primeIdealOf x' = U.property.primeIdealOf y' :=
    PrimeSpectrum.ext ((eq _ hpx).trans (eq _ hpy).symm)
  exact (U.property.fromSpec_primeIdealOf x').symm.trans
    ((congrArg (fun p => U.property.fromSpec p) he).trans
      (U.property.fromSpec_primeIdealOf y'))

include hcoh in
/-- The actual crossing locus is bounded by the number of ordered pairs
of graph vertices; this bound is independent of the ground field. -/
theorem crossing_card_le [IsNoetherianRing A] [IsProper f] (r : ExceptionalFamily f E)
    (D : CartierConfiguration Y E M) (neg : ∀ i, M.entry i i ≤ -2)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) :
    (r.finite_crossingLocus D neg).toFinset.card ≤ (Fintype.card ι)^2 := by
  classical
  let S := crossingLocus E
  letI : Fintype S := (r.finite_crossingLocus D neg).fintype
  have ex (x : S) : ∃ i j : ι, i ≠ j ∧ x.val ∈ (E i).support ∧
      x.val ∈ (E j).support := x.property
  choose a b ne ha hb using ex
  let label : S → ι × ι := fun x => (a x,b x)
  have hi : Function.Injective label := by
    intro x y he
    have ea : a x = a y := congrArg Prod.fst he
    have eb : b x = b y := congrArg Prod.snd he
    apply Subtype.ext
    apply intersection_subsingleton r D neg simple (ne x) ⟨ha x,hb x⟩
    exact ⟨ea.symm ▸ ha y,eb.symm ▸ hb y⟩
  have hc := Fintype.card_le_of_injective label hi
  simpa only [Fintype.card_prod,pow_two,Set.Finite.card_toFinset] using hc

end QHD.StacksBridge.IntrinsicIntersection

#print axioms QHD.StacksBridge.IntrinsicIntersection.length_eq
#print axioms QHD.StacksBridge.IntrinsicIntersection.affine_length
#print axioms QHD.StacksBridge.IntrinsicIntersection.affine_intersections
#print axioms QHD.StacksBridge.IntrinsicIntersection.disjoint_off_edges
