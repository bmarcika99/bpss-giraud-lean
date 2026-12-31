import QHD.StacksBridge.AnalyticExpressions
import QHD.StacksBridge.ComplexAffineCharts
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

/-! # Analytic germs in one affine presentation

For any finite system of algebra generators on an affine neighbourhood
the intrinsic definition agrees with restriction of holomorphic germs
in the ambient coordinate space. A change of generators uses ordinary
fractions whose denominators are nonzero at the point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open scoped Topology ContDiff

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 330000

variable {X S : Scheme.{0}} {p : X ⟶ S} {b : complexSpec ⟶ S}
  {U : X.Opens} {ι : Type} [Fintype ι]

theorem polynomialValue_smooth (b : complexSpec ⟶ S) (P : MvPolynomial ι Γ(S,⊤)) :
    ContDiff ℂ ω (polynomialValue b P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have e : polynomialValue b (MvPolynomial.C r : MvPolynomial ι Γ(S,⊤)) =
        fun _ => constants b r := funext fun _ => MvPolynomial.eval₂Hom_C _ _ _
    rw [e]
    exact contDiff_const
  | add P Q hp hq =>
    have e : polynomialValue b (P + Q) = fun z =>
        polynomialValue b P z + polynomialValue b Q z :=
      funext fun z => map_add (MvPolynomial.eval₂Hom (constants b) z) P Q
    rw [e]
    exact hp.add hq
  | mul_X P j hp =>
    have e : polynomialValue b (P * MvPolynomial.X j) = fun z =>
        polynomialValue b P z * z j := by
      funext z
      unfold polynomialValue
      rw [map_mul, MvPolynomial.eval₂Hom_X']
    rw [e]
    exact hp.mul (contDiff_apply ℂ (fun _ : ι => ℂ) j)

variable {x : Point p b} (hx : center x ∈ U) (a : ι → Γ(X,U))

def localCoordinates : Point p b → ι → ℂ :=
  readTuple (x := x) (fun j => ⟨⟨U, hx⟩, a j⟩)

theorem localCoordinates_eq (y : Point p b) (hy : center y ∈ U) :
    localCoordinates hx a y = coordinates p b a ⟨y, hy⟩ := by
  funext j
  exact readParameter_eq (x := x) ⟨⟨U, hx⟩, a j⟩ y hy

variable (hU : IsAffineOpen U) (onto : Function.Surjective (presentation p a))

include hU onto in
theorem parameter_in_chart (t : Parameter x) :
    ∃ G : (ι → ℂ) → ℂ, ContDiffAt ℂ ∞ G (localCoordinates hx a x) ∧
      ∀ᶠ y in 𝓝 x, readParameter t y = G (localCoordinates hx a y) := by
  obtain ⟨d, r, n, i, hd, he⟩ := local_fraction hU _ hx t.1.property t.2
  obtain ⟨P, hp⟩ := onto r
  obtain ⟨Q, hq⟩ := onto d
  have ep (y : Point p b) (hy : center y ∈ U) :
      polynomialValue b P (localCoordinates hx a y) = value y.hom hy r := by
    rw [localCoordinates_eq hx a y hy, ← evaluate_polynomial, hp] <;> rfl
  have eq (y : Point p b) (hy : center y ∈ U) :
      polynomialValue b Q (localCoordinates hx a y) = value y.hom hy d := by
    rw [localCoordinates_eq hx a y hy, ← evaluate_polynomial, hq] <;> rfl
  have hn : polynomialValue b Q (localCoordinates hx a x) ≠ 0 := by
    rw [eq x hx]
    exact (value_basic x.hom hx d).mp hd
  have hP : ContDiff ℂ ∞ (polynomialValue b P) := (polynomialValue_smooth b P).of_le le_top
  have hQ : ContDiff ℂ ∞ (polynomialValue b Q) := (polynomialValue_smooth b Q).of_le le_top
  refine ⟨fun z => polynomialValue b P z / polynomialValue b Q z ^ n,
    hP.contDiffAt.div (hQ.contDiffAt.pow n) (pow_ne_zero n hn), ?_⟩
  filter_upwards [(domain p b (X.basicOpen d)).isOpen.mem_nhds
    (show x ∈ domain p b (X.basicOpen d) from hd)] with y hy
  have h : center y ∈ U := X.basicOpen_le d hy
  rw [readParameter_eq t y (i hy), he y.hom h hy, ep y h, eq y h]

include hU onto in
theorem tuple_in_chart {J : Type} [Fintype J] (t : J → Parameter x) :
    ∃ G : (ι → ℂ) → J → ℂ, ContDiffAt ℂ ∞ G (localCoordinates hx a x) ∧
      ∀ᶠ y in 𝓝 x, readTuple t y = G (localCoordinates hx a y) := by
  choose g hg h using fun j => parameter_in_chart hx a hU onto (t j)
  refine ⟨fun z j => g j z, contDiffAt_pi.mpr hg, ?_⟩
  have he : ∀ᶠ y in 𝓝 x, ∀ j, readParameter (t j) y = g j (localCoordinates hx a y) :=
    Filter.eventually_all.mpr h
  exact he.mono fun _ hy => funext hy

include hU onto in
theorem expression_in_chart_iff {D : Opens (Point p b)} (f : D → ℂ) :
    HasExpression f x ↔
      ∃ G : (ι → ℂ) → ℂ, ContDiffAt ℂ ∞ G (localCoordinates hx a x) ∧
        ∀ᶠ y in 𝓝 x, ∀ h : y ∈ D, f ⟨y, h⟩ = G (localCoordinates hx a y) := by
  constructor
  · rintro ⟨J, fin, t, F, hF, eF⟩
    letI : Fintype J := fin
    obtain ⟨G, hG, eG⟩ := tuple_in_chart hx a hU onto t
    rw [eG.self_of_nhds] at hF
    refine ⟨F ∘ G, hF.comp _ hG, ?_⟩
    filter_upwards [eF, eG] with y hy he
    intro h
    exact (hy h).trans (congrArg F he)
  · rintro ⟨G, hG, eG⟩
    exact ⟨ι, inferInstance, fun j => ⟨⟨U, hx⟩, a j⟩, G, hG, eG⟩

end QHD.StacksBridge.Analytification
