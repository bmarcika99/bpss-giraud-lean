import QHD.StacksBridge.LogTangentAffine
import QHD.StacksBridge.DifferentialFrames

/-! # The sheaf of logarithmic fields in the Giraud calculation

The two-chart normal derivative takes values in a sum of twists on the
parametrized lines. The geometric maps take values in dual conormals.
We compare their kernels inside the tangent sheaf on an affine basis.
This also identifies the two inclusions into the tangent sheaf.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000

universe u v

namespace QHD.StacksBridge.OpenCech

open QHD.Numerical LogTangent

attribute [local instance] normalSum_qc

variable {X : Scheme.{u}} {U W : X.affineOpens} {V : Cover X}

/-- Test vanishing on the affine opens contained in either chart. -/
theorem Cover.app_zero_iff_on_affines (V : Cover X) {F G : X.Modules} (a : F ⟶ G)
    (B : X.Opens) (s : Γ(F,B)) :
    a.app B s = 0 ↔ ∀ (W : X.affineOpens) (l : W.val ≤ B),
      (W.val ≤ V.U ∨ W.val ≤ V.V) → a.app W.val (res F l s) = 0 := by
  constructor
  · intro h W l _
    rw [app_res,h]
    exact map_zero (res G l).hom
  · intro h
    apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
    intro x hx
    have hc : x ∈ V.U ∨ x ∈ V.V := by
      change x ∈ V.U ⊔ V.V
      rw [V.covers]
      exact TopologicalSpace.Opens.mem_top _
    have hw : ∃ W : X.affineOpens, x ∈ W.val ∧ W.val ≤ B ∧
        (W.val ≤ V.U ∨ W.val ≤ V.V) := by
      rcases hc with h₁ | h₂
      · obtain ⟨W,hxW,hW⟩ := AlgebraicGeometry.exists_affineOpen_mem_le x (B ⊓ V.U) ⟨hx,h₁⟩
        exact ⟨W,hxW,hW.trans inf_le_left,Or.inl (hW.trans inf_le_right)⟩
      · obtain ⟨W,hxW,hW⟩ := AlgebraicGeometry.exists_affineOpen_mem_le x (B ⊓ V.V) ⟨hx,h₂⟩
        exact ⟨W,hxW,hW.trans inf_le_left,Or.inr (hW.trans inf_le_right)⟩
    obtain ⟨W,hxW,l,k⟩ := hw
    refine ⟨W.val,l,hxW,?_⟩
    exact (app_res a l s).symm.trans ((h W l k).trans (map_zero (res G l).hom).symm)

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

/-- For a principal component the geometric criterion reduces to
divisibility of the derivative of one equation. -/
theorem ComponentEquation.normal_zero_iff {i : ι} (e : ComponentEquation E i U)
    [Algebra K Γ(X,U.val)] (base : OverBase ρ f U.val)
    (t : Γ(tangentSheaf (resolutionOver ρ f),U.val)) :
    (normalDerivativeMap (resolutionOver ρ f) (E i).subschemeι).app U.val t = 0 ↔
      e.x ∣ Tangent.action ρ f base t e.x := by
  rw [normalDerivativeMap_subscheme_iff (resolutionOver ρ f) (E i) U t]
  let δ := Tangent.action ρ f base t
  change (∀ x ∈ (E i).ideal U, δ x ∈ (E i).ideal U) ↔ e.x ∣ δ e.x
  constructor
  · intro h
    exact (e.ideal _).mp (h e.x ((e.ideal _).mpr (dvd_refl _)))
  · intro h x hx
    obtain ⟨y,rfl⟩ := (e.ideal x).mp hx
    apply (e.ideal _).mpr
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h y)

variable [(structureModule X).IsCoherent]
    [(tangentSheaf (resolutionOver ρ f)).IsQuasicoherent]

/-- Restrict the normal derivative to a smaller affine. Naturality
first gives the identity on sections from the large chart. Affine
descent extends it to every section on the smaller chart. -/
theorem NormalChart.normal_kernel_below (G : NormalChart Y E U)
    (C : CartierConfiguration Y E M) [Algebra K Γ(X,U.val)] (base : OverBase ρ f U.val)
    (β : tangentSheaf (resolutionOver ρ f) ⟶ normalSum Y M)
    (hβ : ∀ t, β.app U.val t = (G.affine C (Tangent.action ρ f base)).normal t)
    (k : W.val ≤ U.val) (s : Γ(tangentSheaf (resolutionOver ρ f),W.val)) :
    β.app W.val s = 0 ↔
      ∀ i, (normalDerivativeMap (resolutionOver ρ f) (E i).subschemeι).app W.val s = 0 := by
  let T := tangentSheaf (resolutionOver ρ f)
  letI : Algebra K Γ(X,W.val) := sectionAlgebra ρ f W.val
  let b : OverBase ρ f W.val := sectionAlgebra_overBase ρ f W.val
  let H := G.restrictTo (V := W) k
  let D := H.affine C (Tangent.action ρ f b)
  let a := OpenAction.ofHom β U.val
  obtain ⟨d,hd⟩ := OpenAction.extend (F := T) (G := normalSum Y M)
    (U := W.val) W.property D.normal
  have compat (t : Γ(T,U.val)) :
      d.app W.val le_rfl (res T k t) =
        res (normalSum Y M) k (a.app U.val le_rfl t) :=
    (hd _).trans ((G.normal_res H C k (Tangent.action ρ f base) (Tangent.action ρ f b)
      (Tangent.action_restricts ρ f k base b) t).symm.trans
        (congrArg (res (normalSum Y M) k) (hβ t).symm))
  have eq : β.app W.val s = D.normal s :=
    (congrArg (fun m : Γ(T,W.val) ⟶ Γ(normalSum Y M,W.val) => m s)
      (a.agree d U.property k compat W.val le_rfl)).trans (hd s)
  rw [eq,D.kernel]
  exact forall_congr' fun i => ((H.eqn i).normal_zero_iff b s).symm

namespace TangentCharts

variable [IsProper f] (D : TangentCharts Y E M V)

/-- The normal-bundle presentation used by the two-open computation. -/
abbrev equationPresentation (h : D.transverse) :
    NormalPresentation Y M (tangentSheaf (resolutionOver ρ f)) :=
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  (D.ambient.equations h).presentation

theorem equation_kernel_affine (h : D.transverse) (W : X.affineOpens)
    (k : W.val ≤ V.U ∨ W.val ≤ V.V) (s : Γ(tangentSheaf (resolutionOver ρ f),W.val)) :
    (D.equationPresentation h).derivative.app W.val s = 0 ↔
      ∀ i, (normalDerivativeMap (resolutionOver ρ f) (E i).subschemeι).app W.val s = 0 := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  let P := D.equationPresentation h
  rcases k with l | r
  · exact D.ambient.first.normal_kernel_below (W := W) D.divisors
      (sectionAlgebra_overBase ρ f V.U) P.derivative P.on_left l s
  · exact D.ambient.second.normal_kernel_below (W := W) D.divisors
      (sectionAlgebra_overBase ρ f V.V) P.derivative P.on_right r s

/-- Equality as subsheaves of the same ambient tangent sheaf. -/
theorem logarithmicTangentSubmodule_eq (h : D.transverse) :
    logarithmicTangentSubmodule (resolutionOver ρ f) E =
      _root_.SheafOfModules.Submodule.ker (D.equationPresentation h).derivative := by
  let p := resolutionOver ρ f
  let β := (D.equationPresentation h).derivative
  apply _root_.SheafOfModules.Submodule.ext
  apply PresheafOfModules.Submodule.ext
  rintro ⟨B⟩
  apply Submodule.ext
  intro t
  change t ∈ (logarithmicTangentSubmodule p E).obj (op B) ↔ β.app B t = 0
  rw [mem_logarithmicTangentSubmodule_iff]
  constructor
  · intro ht
    refine (V.app_zero_iff_on_affines β B t).2 ?_
    intro W l k
    apply (D.equation_kernel_affine h W k _).2
    intro i
    exact (V.app_zero_iff_on_affines (normalDerivativeMap p (E i).subschemeι) B t).1
      (ht i) W l k
  · intro ht i
    refine (V.app_zero_iff_on_affines (normalDerivativeMap p (E i).subschemeι) B t).2 ?_
    intro W l k
    exact (D.equation_kernel_affine h W k _).1
      ((V.app_zero_iff_on_affines β B t).1 ht W l k) i

/-- The identification with the categorical kernel commutes with the
two inclusions of logarithmic fields in ordinary fields. -/
theorem exists_logarithmicTangentIso (h : D.transverse) :
    ∃ e : logarithmicTangentSheaf (resolutionOver ρ f) E ≅ (D.equationPresentation h).logSheaf,
      e.hom ≫ kernel.ι (D.equationPresentation h).derivative =
        logarithmicTangentInclusion (resolutionOver ρ f) E := by
  let β := (D.equationPresentation h).derivative
  have compare (L : (tangentSheaf (resolutionOver ρ f)).Submodule)
      (hL : L = _root_.SheafOfModules.Submodule.ker β) :
      ∃ e : L.toSheafOfModules ≅ kernel β, e.hom ≫ kernel.ι β = L.ι := by
    subst L
    exact ⟨_root_.SheafOfModules.Submodule.kerIsoKernel β,
      _root_.SheafOfModules.Submodule.kerIsoKernel_hom_comp_ι β⟩
  exact compare _ (D.logarithmicTangentSubmodule_eq h)

end TangentCharts
end QHD.StacksBridge.OpenCech
