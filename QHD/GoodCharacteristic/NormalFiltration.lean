import QHD.Geometry.TerminalFiltration

/-! # Terminal exactness with finitely many invertible normal scalars

Unlike NormalFiltration, this interface uses no algebra structure over Q.
The allowed layers must be justified by the geometric construction of the
filtration. In particular it is not permissible to use this result by merely
asserting that a positive rational residue remains nonzero in characteristic p.
-/

namespace QHD.Geometry

universe u v
variable {K : Type u} [Field K] {ι : Type v}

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

/-- The old characteristic-zero filtration embeds in the new interface.
This verifies compatibility without modifying the existing proof. -/
theorem NormalFiltration.toBounded [Algebra ℚ K] {r : ι → ℚ} {B : LogRow K}
    (h : NormalFiltration r B) :
    BoundedNormalFiltration (fun i n => algebraMap ℚ K (r i + n))
      (fun _ _ => True) B := by
  induction h with
  | empty B l s o => exact .empty B l s o
  | step B C _ i n V T il is' io pl ps po el es eo l0 l1 p0 p1 flat ih =>
    exact .step B C ih i n trivial V T il is' io pl ps po el es eo l0 l1 p0 p1 flat

end QHD.Geometry
