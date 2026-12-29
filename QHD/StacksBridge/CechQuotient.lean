import QHD.StacksBridge.SheafCechFlags

/-!
# A natural linear Čech comparison in degree one

Here the source of the comparison is defined directly by the two
restrictions, independently of derived cohomology. The induced map
of quotients acts by applying the sheaf morphism on the intersection.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (B : Cover X) (F : X.Modules)

def differences : Submodule K (fieldSections ρ f F B.over) :=
  LinearMap.range
    (((restrict ρ f F B.l).comp
      (LinearMap.fst K (fieldSections ρ f F B.U) (fieldSections ρ f F B.V))) -
     ((restrict ρ f F B.r).comp
      (LinearMap.snd K (fieldSections ρ f F B.U) (fieldSections ρ f F B.V))))

theorem mem_differences (x : fieldSections ρ f F B.over) :
    x ∈ differences ρ f B F ↔ Difference B F x := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨(a,b),h⟩

abbrev First := (fieldSections ρ f F B.over) ⧸ (differences ρ f B F)

abbrev classOf := (differences ρ f B F).mkQ

theorem boundary_zero_iff (z : fieldSections ρ f F B.over) :
    fieldBoundary ρ f B F z = 0 ↔ z ∈ differences ρ f B F :=
  (fieldBoundary_kernel ρ f B F z).trans (mem_differences ρ f B F z).symm

def compareOne : First ρ f B F →ₗ[K] fieldH ρ f 1 F :=
  (differences ρ f B F).liftQ (fieldBoundary ρ f B F)
    (fun z hz => LinearMap.mem_ker.mpr ((boundary_zero_iff ρ f B F z).mpr hz))

theorem compare_class (z : fieldSections ρ f F B.over) :
    compareOne ρ f B F (classOf ρ f B F z) = fieldBoundary ρ f B F z := rfl

theorem compare_injective : Function.Injective (compareOne ρ f B F) := by
  intro x y he
  have hz : compareOne ρ f B F (x-y) = 0 := by rw [map_sub,he,sub_self]
  apply sub_eq_zero.mp
  obtain ⟨z,hz'⟩ := (differences ρ f B F).mkQ_surjective (x-y)
  rw [← hz'] at hz ⊢
  change fieldBoundary ρ f B F z = 0 at hz
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact (boundary_zero_iff ρ f B F z).mp hz

def comparison [F.IsQuasicoherent] : First ρ f B F ≃ₗ[K] fieldH ρ f 1 F :=
  LinearEquiv.ofBijective (compareOne ρ f B F)
    ⟨compare_injective ρ f B F,by
      intro y
      obtain ⟨z,hz⟩ := fieldBoundary_onto ρ f B F y
      exact ⟨classOf ρ f B F z,hz⟩⟩

variable {F} {G : X.Modules}

def firstMap (φ : F ⟶ G) : First ρ f B F →ₗ[K] First ρ f B G :=
  (differences ρ f B F).mapQ (differences ρ f B G) (sectionMap ρ f B.over φ) (by
    intro z hz
    change sectionMap ρ f B.over φ z ∈ differences ρ f B G
    rw [← boundary_zero_iff,← fieldBoundary_natural,
      (boundary_zero_iff ρ f B F z).mpr hz,map_zero])

theorem comparison_natural [F.IsQuasicoherent] [G.IsQuasicoherent] (φ : F ⟶ G)
    (x : First ρ f B F) :
    comparison ρ f B G (firstMap ρ f B φ x) =
      fieldMap ρ f 1 φ (comparison ρ f B F x) := by
  obtain ⟨z,rfl⟩ := (differences ρ f B F).mkQ_surjective x
  exact (fieldBoundary_natural ρ f B φ z).symm

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.comparison
#print axioms QHD.StacksBridge.OpenCech.comparison_natural
