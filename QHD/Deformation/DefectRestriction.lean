import QHD.Deformation.DefectSupport

/-! # Reduction of the tangent module onto the defect

Let I be the annihilator of the lifting quotient. For the restriction
of the tangent module to Spec(A/I) only the scalar rule, surjectivity
and the inclusion ker(res) ⊆ I Der are needed. The map from that
restriction to the lifting defect and its surjectivity are proved here.
-/

noncomputable section

namespace QHD.Deformation
open scoped Pointwise

universe u

variable {K A B : Type u} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] {π : B →ₐ[K] A}
    {h : Function.Surjective π} {t : B}

theorem defectIdeal_smul_le (h : Function.Surjective π) (t : B) :
    defectIdeal h t • (⊤ : Submodule A (Derivation K A A)) ≤ verticalSubmodule h t := by
  refine Submodule.smul_le.2 fun a ha v _ => ?_
  have hz : a • (verticalSubmodule h t).mkQ v = 0 := Module.mem_annihilator.mp ha _
  rw [← map_smul] at hz
  exact (Submodule.Quotient.mk_eq_zero (verticalSubmodule h t)).mp hz

/-- Reduction to the full annihilator subscheme, retaining any nilpotents. -/
abbrev reducedTangent (h : Function.Surjective π) (t : B) :=
  Derivation K A A ⧸ (defectIdeal h t • (⊤ : Submodule A (Derivation K A A)))

structure TangentReduction (h : Function.Surjective π) (t : B)
    (M : ModuleCat.{u} (defectRing h t)) where
  restrict : Derivation K A A →+ M
  onto : Function.Surjective restrict
  scale : ∀ a : A, ∀ v, restrict (a • v) =
    Ideal.Quotient.mk (defectIdeal h t) a • restrict v
  kernel : ∀ v, restrict v = 0 →
    v ∈ defectIdeal h t • (⊤ : Submodule A (Derivation K A A))

namespace TangentReduction

variable {M : ModuleCat.{u} (defectRing h t)} (D : TangentReduction h t M)

/-- Given the usual pullback identification, the reduction map and
its kernel condition follow from the module quotient. -/
def ofQuotient (h : Function.Surjective π) (t : B) {N : ModuleCat.{u} (defectRing h t)}
    (e : reducedTangent h t ≃ₗ[defectRing h t] N) : TangentReduction h t N := by
  let P := defectIdeal h t • (⊤ : Submodule A (Derivation K A A))
  exact {
    restrict := e.toLinearMap.toAddMonoidHom.comp P.mkQ.toAddMonoidHom
    onto := e.surjective.comp P.mkQ_surjective
    scale := fun a v => by
      change e (P.mkQ (a • v)) = Ideal.Quotient.mk (defectIdeal h t) a • e (P.mkQ v)
      exact map_smul e (Ideal.Quotient.mk (defectIdeal h t) a) (P.mkQ v)
    kernel := fun v hv => by
      change e (P.mkQ v) = 0 at hv
      have hv' := e.injective (hv.trans (map_zero e).symm)
      exact (Submodule.Quotient.mk_eq_zero P).mp hv' }

private theorem same_class {x y : Derivation K A A} (e : D.restrict x = D.restrict y) :
    (verticalSubmodule h t).mkQ x = (verticalSubmodule h t).mkQ y := by
  apply (Submodule.Quotient.eq (verticalSubmodule h t)).mpr
  exact defectIdeal_smul_le h t (D.kernel _ (by rw [map_sub,e,sub_self]))

private def representative (x : M) : Derivation K A A := Classical.choose (D.onto x)

private theorem represents (x : M) : D.restrict (D.representative x) = x :=
  Classical.choose_spec (D.onto x)

def projection : M →ₗ[defectRing h t] supportedDefect h t where
  toFun x := (verticalSubmodule h t).mkQ (D.representative x)
  map_add' x y := by
    change (verticalSubmodule h t).mkQ _ = (verticalSubmodule h t).mkQ (D.representative x) +
      (verticalSubmodule h t).mkQ (D.representative y)
    rw [← map_add]
    apply D.same_class
    rw [map_add,D.represents,D.represents,D.represents]
  map_smul' c x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective c
    change (verticalSubmodule h t).mkQ _ = a • (verticalSubmodule h t).mkQ (D.representative x)
    rw [← map_smul]
    apply D.same_class
    rw [D.scale,D.represents,D.represents]

theorem projection_restrict (v : Derivation K A A) :
    D.projection (D.restrict v) = (verticalSubmodule h t).mkQ v :=
  D.same_class (D.represents _)

theorem projection_onto : Function.Surjective D.projection := by
  intro y
  obtain ⟨v,hv⟩ := (verticalSubmodule h t).mkQ_surjective (show defectModule h t from y)
  exact ⟨D.restrict v,(D.projection_restrict v).trans hv⟩

theorem projection_zero (v : Derivation K A A) :
    D.projection (D.restrict v) = 0 ↔
      ∃ δ : Derivation K B B, δ t = 0 ∧ ∀ b, v (π b) = π (δ b) := by
  rw [D.projection_restrict]
  exact Submodule.Quotient.mk_eq_zero (verticalSubmodule h t)

end TangentReduction
end QHD.Deformation

#print axioms QHD.Deformation.defectIdeal_smul_le
#print axioms QHD.Deformation.TangentReduction.ofQuotient
#print axioms QHD.Deformation.TangentReduction.projection_onto
#print axioms QHD.Deformation.TangentReduction.projection_zero
