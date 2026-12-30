import QHD.Geometry.ExactExtension
import QHD.Geometry.ExactDimensions

/-! The terminal comparison on a finite thickening. All maps here are
K-linear, since a connection differential is not O-linear. A filtration
of the rows by normal-coordinate quotients gives exactness; the
two-open Čech calculation then gives exactness at H¹(S). -/

namespace QHD.Geometry

universe u v
variable {K : Type u} [Field K] {ι : Type v}

structure LogRow (K : Type u) [Field K] where
  L : ModuleCat.{u} K
  S : ModuleCat.{u} K
  O : ModuleCat.{u} K
  a : L →ₗ[K] S
  b : S →ₗ[K] O

/-- The actual field-valued normal scalar must be invertible on every
allowed layer. This formulation is independent of characteristic. -/
inductive BoundedNormalFiltration (r : ι → ℕ → K) (allowed : ι → ℕ → Prop) :
    LogRow K → Prop where
  | empty (B : LogRow K) (l : Subsingleton B.L) (s : Subsingleton B.S)
      (o : Subsingleton B.O) : BoundedNormalFiltration r allowed B
  | step (B C : LogRow K) (prev : BoundedNormalFiltration r allowed C)
      (i : ι) (n : ℕ) (hn : allowed i n) (V : ModuleCat.{u} K) (T : V →ₗ[K] V)
      (il : V →ₗ[K] B.L) (is' : (V × V) →ₗ[K] B.S) (io : V →ₗ[K] B.O)
      (pl : B.L →ₗ[K] C.L) (ps : B.S →ₗ[K] C.S) (po : B.O →ₗ[K] C.O)
      (el : ExactThree il pl) (es : ExactThree is' ps) (eo : ExactThree io po)
      (left₀ : ∀ x, B.a (il x) = is' (normalD0Linear (r i n) T x))
      (left₁ : ∀ x, B.b (is' x) = io (normalD1Linear (r i n) T x))
      (right₀ : ∀ x, ps (B.a x) = C.a (pl x))
      (right₁ : ∀ x, po (B.b x) = C.b (ps x))
      (flat : ∀ x, B.b (B.a x) = 0) : BoundedNormalFiltration r allowed B

theorem BoundedNormalFiltration.exact {r : ι → ℕ → K} {allowed : ι → ℕ → Prop}
    {B : LogRow K} (h : BoundedNormalFiltration r allowed B)
    (hr : ∀ i n, allowed i n → r i n ≠ 0) : ExactThree B.a B.b := by
  induction h with
  | empty B l s o =>
    exact ⟨fun _ _ _ => l.elim _ _, fun _ => ⟨0, o.elim _ _⟩,
      fun y => ⟨fun _ => ⟨0, s.elim _ _⟩, fun _ => o.elim _ _⟩⟩
  | step B C _ i n hn V T il is' io pl ps po el es eo l0 l1 p0 p1 flat ih =>
    exact exact_of_extension _ _ B.a B.b C.a C.b il is' io pl ps po
      (normal_exact_three _ (hr i n hn) T) ih el es eo l0 l1 p0 p1 flat

/-- Each kernel is described in local coordinates by the normal Euler
operator and a tangential operator. The filtration is finite by construction.
Its existence on the chosen charts is a geometric input. -/
inductive NormalFiltration [Algebra ℚ K] (r : ι → ℚ) : LogRow K → Prop where
  | empty (B : LogRow K) (l : Subsingleton B.L) (s : Subsingleton B.S)
      (o : Subsingleton B.O) : NormalFiltration r B
  | step (B C : LogRow K) (prev : NormalFiltration r C)
      (i : ι) (n : ℕ) (V : ModuleCat.{u} K) (T : V →ₗ[K] V)
      (il : V →ₗ[K] B.L) (is' : (V × V) →ₗ[K] B.S) (io : V →ₗ[K] B.O)
      (pl : B.L →ₗ[K] C.L) (ps : B.S →ₗ[K] C.S) (po : B.O →ₗ[K] C.O)
      (el : ExactThree il pl) (es : ExactThree is' ps) (eo : ExactThree io po)
      (left₀ : ∀ x, B.a (il x) = is' (normalD0Linear (algebraMap ℚ K (r i + n)) T x))
      (left₁ : ∀ x, B.b (is' x) = io (normalD1Linear (algebraMap ℚ K (r i + n)) T x))
      (right₀ : ∀ x, ps (B.a x) = C.a (pl x))
      (right₁ : ∀ x, po (B.b x) = C.b (ps x))
      (flat : ∀ x, B.b (B.a x) = 0) : NormalFiltration r B

/-- The unbounded rational-residue interface is a special case of the
field-valued filtration. -/
theorem NormalFiltration.toBounded [Algebra ℚ K] {r : ι → ℚ} {B : LogRow K}
    (h : NormalFiltration r B) :
    BoundedNormalFiltration (fun i n => algebraMap ℚ K (r i + n))
      (fun _ _ => True) B := by
  induction h with
  | empty B l s o => exact .empty B l s o
  | step B C _ i n V T il is' io pl ps po el es eo l0 l1 p0 p1 flat ih =>
    exact .step B C ih i n trivial V T il is' io pl ps po el es eo l0 l1 p0 p1 flat

/-- Forgetting the layer bound is safe once the actual scalar is the
shifted rational residue. Keep the legacy inductive interface intact. -/
theorem NormalFiltration.ofBounded [Algebra ℚ K] {r : ι → ℚ}
    {allowed : ι → ℕ → Prop} {B : LogRow K}
    (h : BoundedNormalFiltration (fun i n => algebraMap ℚ K (r i + n)) allowed B) :
    NormalFiltration r B := by
  induction h with
  | empty B l s o => exact .empty B l s o
  | step B C _ i n _ V T il is' io pl ps po el es eo l0 l1 p0 p1 flat ih =>
    exact .step B C ih i n V T il is' io pl ps po el es eo l0 l1 p0 p1 flat

theorem NormalFiltration.exact [Algebra ℚ K] {r : ι → ℚ} {B : LogRow K}
    (h : NormalFiltration r B) (hr : ∀ i, 0 < r i) : ExactThree B.a B.b :=
  BoundedNormalFiltration.exact h.toBounded
    (fun i n _ => shifted_residue_ne_zero (K := K) (r i) (hr i) n)

/-- A two-open presentation. The first row is the direct sum of sections
on the two charts, the second is sections on their intersection. -/
structure CechPresentation (HL HS HO : ModuleCat.{u} K) where
  charts : LogRow K
  overlap : LogRow K
  dl : charts.L →ₗ[K] overlap.L
  ds : charts.S →ₗ[K] overlap.S
  do' : charts.O →ₗ[K] overlap.O
  sqL : ∀ x, overlap.a (dl x) = ds (charts.a x)
  sqS : ∀ x, overlap.b (ds x) = do' (charts.b x)
  ql : overlap.L →ₗ[K] HL
  qs : overlap.S →ₗ[K] HS
  qo : overlap.O →ₗ[K] HO
  el : Function.Exact dl ql
  es : Function.Exact ds qs
  eo : Function.Exact do' qo
  sl : Function.Surjective ql
  ss : Function.Surjective qs
  so : Function.Surjective qo

variable {HL HS HO : ModuleCat.{u} K}

private theorem descend_map {U V W H G : ModuleCat.{u} K}
    (d : U →ₗ[K] V) (q : V →ₗ[K] H) (p : W →ₗ[K] G) (f : V →ₗ[K] W)
    (e : Function.Exact d q) (s : Function.Surjective q) (h : ∀ x, p (f (d x)) = 0) :
    ∃ a : H →ₗ[K] G, ∀ x, a (q x) = p (f x) := by
  have hk : LinearMap.ker q ≤ LinearMap.ker (p.comp f) := by
    intro x hx
    obtain ⟨y,rfl⟩ := (e x).mp (LinearMap.mem_ker.mp hx)
    exact LinearMap.mem_ker.mpr (h y)
  exact ⟨(LinearMap.liftOfSurjective (f := q) s) ⟨p.comp f,hk⟩, fun x =>
    LinearMap.equivOfSurjective_apply (f := q) s hk (m := x)⟩

theorem CechPresentation.exact_middle (P : CechPresentation HL HS HO)
    (surj : Function.Surjective P.charts.b)
    (ex : ExactThree P.overlap.a P.overlap.b) :
    ∃ (a : HL →ₗ[K] HS) (b : HS →ₗ[K] HO), ExactAt a b := by
  obtain ⟨a,ha⟩ := descend_map P.dl P.ql P.qs P.overlap.a P.el P.sl (by
    intro x
    rw [P.sqL]
    exact (P.es _).mpr ⟨_,rfl⟩)
  obtain ⟨b,hb⟩ := descend_map P.ds P.qs P.qo P.overlap.b P.es P.ss (by
    intro x
    rw [P.sqS]
    exact (P.eo _).mpr ⟨_,rfl⟩)
  refine ⟨a,b,exact_at_of_function ?_⟩
  intro y
  obtain ⟨v,rfl⟩ := P.ss y
  rw [hb]
  constructor
  · intro hv
    obtain ⟨z,hz⟩ := (P.eo _).mp hv
    obtain ⟨w,rfl⟩ := surj z
    have hc : P.overlap.b (v - P.ds w) = 0 := by
      rw [map_sub, P.sqS, hz, sub_self]
    obtain ⟨x,hx⟩ := (ex.2.2 _).mp hc
    have hd : P.qs (P.ds w) = 0 := (P.es _).mpr ⟨w,rfl⟩
    exact ⟨P.ql x, by rw [ha,hx,map_sub,hd,sub_zero]⟩
  · rintro ⟨x,hx⟩
    obtain ⟨u,rfl⟩ := P.sl x
    rw [← hb, ← hx, ha, hb, (ex.2.2 (P.overlap.a u)).mpr ⟨u,rfl⟩, map_zero]

def HasBoundedNormalCharts (r : ι → ℕ → K) (allowed : ι → ℕ → Prop)
    (HL HS HO : ModuleCat.{u} K) : Prop :=
  ∃ P : CechPresentation HL HS HO,
    BoundedNormalFiltration r allowed P.charts ∧
    BoundedNormalFiltration r allowed P.overlap

theorem terminal_dimension_of_bounded_normal_charts
    {r : ι → ℕ → K} {allowed : ι → ℕ → Prop} {HL HS HO : ModuleCat.{u} K}
    (hr : ∀ i n, allowed i n → r i n ≠ 0)
    (m : HasBoundedNormalCharts r allowed HL HS HO)
    [FiniteDimensional K HL] [FiniteDimensional K HS] [FiniteDimensional K HO] :
    Module.finrank K HS ≤ Module.finrank K HL + Module.finrank K HO := by
  obtain ⟨P,c,o⟩ := m
  obtain ⟨_,_,h⟩ := P.exact_middle (c.exact hr).2.1 (o.exact hr)
  exact exact_dim_le h

def HasNormalCharts [Algebra ℚ K] (r : ι → ℚ) (HL HS HO : ModuleCat.{u} K) : Prop :=
  ∃ P : CechPresentation HL HS HO, NormalFiltration r P.charts ∧ NormalFiltration r P.overlap

theorem terminal_dimension [Algebra ℚ K] {r : ι → ℚ} (hr : ∀ i, 0 < r i)
    (m : HasNormalCharts r HL HS HO)
    [FiniteDimensional K HL] [FiniteDimensional K HS] [FiniteDimensional K HO] :
    Module.finrank K HS ≤ Module.finrank K HL + Module.finrank K HO := by
  obtain ⟨P,c,o⟩ := m
  exact terminal_dimension_of_bounded_normal_charts
    (r := fun i n => algebraMap ℚ K (r i + n)) (allowed := fun _ _ => True)
    (fun i n _ => shifted_residue_ne_zero (K := K) (r i) (hr i) n)
    ⟨P,c.toBounded,o.toBounded⟩

end QHD.Geometry

#print axioms QHD.Geometry.NormalFiltration.exact
#print axioms QHD.Geometry.CechPresentation.exact_middle
#print axioms QHD.Geometry.terminal_dimension
