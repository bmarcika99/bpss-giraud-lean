import QHD.StacksBridge.NormalClassValues

/-! # Affine normal symbols on positive powers of the diagonal ideal -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  [Algebra K X.functionField] {p : X ⟶ Spec (.of K)} [IsSeparated p] [Smooth p]
  {q : ℕ} {v : ∀ (U : X.Opens) [Nonempty U],
    localH p (sym p.relativeDifferentials (q + 1)) U →ₗ[K] genericForms X.functionField (q + 1)}
  {A B : X.affineOpens} [Nonempty A.val] [Nonempty B.val]

/-- Descent to the chosen tensor coordinates, with the representative
retained for comparing two charts. -/
theorem symbol_on_chart (hp : Coefficients (RingHom.id K) p)
    (hv : Displays p (sym p.relativeDifferentials (q + 1)) v)
    {U : Submodule K X.functionField} {i : X.functionField ⊗[K] X.functionField}
    (e : ∀ z, z ∈ coordinateAlgebra (segre U) i ↔ ∃ r, rectValue A B hp r = z) :
    ∃ σ : diagonalPower U i (q + 1) →ₗ[K] LinearMap.range (v (onDiag p A B)),
      Function.Surjective σ ∧ (∀ r, σ r = 0 ↔ r.val ∈ diagonalPower U i (q + 2)) ∧
      ∀ r, ∃ t : ↥(diagIdeal p (rectangle p A B) ^ (q + 1)),
        rectValue A B hp t.val = r.val ∧ (σ r).val = classValue v A B t := by
  let I := diagIdeal p (rectangle p A B)
  let P := diagonalPower U i (q + 1)
  let V := onDiag p A B
  have rep (r : P) : ∃ t : ↥(I ^ (q + 1)), rectValue A B hp t.val = r.val := by
    obtain ⟨z, hz, he⟩ := (rect_power A B hp U e q r.val).mp r.property
    exact ⟨⟨z,hz⟩, he⟩
  choose t ht using rep
  have unique (r : P) (u : ↥(I ^ (q + 1))) (h : rectValue A B hp u.val = r.val) :
      t r = u := Subtype.ext (rect_inj A B hp ((ht r).trans h.symm))
  let a := localClass p (rectangle p A B) (q + 1)
  let f (r : P) : LinearMap.range (v V) := ⟨v V (a (t r)), ⟨_,rfl⟩⟩
  have hadd (r s : P) : f (r + s) = f r + f s := by
    have hu : t (r + s) = t r + t s := unique _ _ (by
      change rectValue A B hp ((t r).val + (t s).val) = r.val + s.val
      rw [map_add, ht, ht])
    apply Subtype.ext
    change v V (a (t (r + s))) = v V (a (t r)) + v V (a (t s))
    rw [hu, map_add a]
    exact (v V).map_add (a (t r)) (a (t s))
  have hsmul (k : K) (r : P) : f (k • r) = k • f r := by
    let c := fromLeft p A B (sectionScalar p A.val k)
    have h : (t (k • r)).val = c * (t r).val := by
      apply rect_inj A B hp
      rw [ht, map_mul, ht, show rectValue A B hp c = _ from rect_scalar A B hp k]
      exact Algebra.smul_def k r.val
    apply Subtype.ext
    change classValue v A B (t (k • r)) = k • classValue v A B (t r)
    rw [classValue_times hp hv c _ _ h, show rectValue A B hp c = _ from rect_scalar A B hp k,
      AlgHom.commutes, algebraMap_smul]
  let σ : P →ₗ[K] LinearMap.range (v V) :=
    { toFun := f, map_add' := hadd, map_smul' := hsmul }
  refine ⟨σ, ?_, ?_, fun r => ⟨t r, ht r, rfl⟩⟩
  · rintro ⟨_, z, rfl⟩
    obtain ⟨u, hu⟩ := class_onto p (rectangle p A B) (q + 1) z
    let r : P := ⟨rectValue A B hp u.val, (rect_power A B hp U e q _).mpr
      ⟨u.val,u.property,rfl⟩⟩
    refine ⟨r, Subtype.ext ?_⟩
    change v V (a (t r)) = v V z
    rw [unique r u rfl]
    exact congrArg (v V) hu
  · intro r
    have hk : σ r = 0 ↔ a (t r) = 0 := by
      constructor
      · intro hh
        apply hv.1 V
        exact (congrArg Subtype.val hh).trans (map_zero (v V)).symm
      · intro hh
        apply Subtype.ext
        change v V (a (t r)) = 0
        exact (congrArg (v V) hh).trans (map_zero (v V))
    rw [hk, show a (t r) = 0 ↔ (t r).val ∈ I ^ (q + 2) from
      class_zero p (rectangle p A B) (q + 1) (t r), rect_power A B hp U e (q + 1)]
    constructor
    · exact fun h => ⟨_, h, ht r⟩
    · rintro ⟨b, hb, he⟩
      rw [rect_inj A B hp ((ht r).trans he.symm)]
      exact hb

end QHD.StacksBridge.Noether
