import QHD.Log.NormalResidue
import QHD.Numerical.OrderedResidues

/-!
# Divisorial regularity and the restriction square

The input consists of rational representatives of sections, a criterion
for a rational top form to be regular, and the coordinate descriptions
of the restriction maps. No differential or map between global sections
occurs in these hypotheses. Only the generic points of the exceptional
components are needed to identify the restrictions of sections.
-/

noncomputable section

namespace QHD.Log
open QHD.Numerical QHD.Numerical.Intersection

variable {ι K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The order on the nth power of the local frame is -n aᵢ.
All twists use this same rational trivialization. The determinant
conditions identify the top form with coefficient 1 with the unit of O.
The branch equations are nonunits in the respective local rings. -/
structure Atlas (P : Plane K F) (a : RCycle ι) where
  branch : ι → Transverse P
  ordinary : Set (Chart P)
  proper : ∀ i, ¬ (branch i).chart.vanishes 1
  det : ∀ i, (branch i).chart.top 0 1 = 1
  ordinaryDet : ∀ C ∈ ordinary, C.top 0 1 = 1
  divisor : ∀ i, ((branch i).m : ℚ) = -(P.n : ℚ) * a i

variable {P : Plane K F} {a : RCycle ι} {A : Atlas P a} {B : ICycle ι}

/-- The normal coefficient in the actual field, defined even in positive
characteristic. The rational Chern class is not cast into K. -/
def Atlas.weightScalar (A : Atlas P a) (B : ICycle ι) (i : ι) : K :=
  ((A.branch i).m : K) / (P.n : K) + (B i : K)

theorem Atlas.weight_eq_map_weightScalar (A : Atlas P a) (B : ICycle ι) (i : ι) :
    (A.branch i).toFrame.weight (B i) = algebraMap K F (A.weightScalar B i) := by
  simp only [Atlas.weightScalar, Frame.weight, map_add, map_div₀, map_intCast, map_natCast]

theorem Atlas.weight [Algebra ℚ K] (A : Atlas P a) (B : ICycle ι) (i : ι) :
    (A.branch i).toFrame.weight (B i) =
      algebraMap K F (algebraMap ℚ K (residue a B i)) := by
  have he := congrArg (fun q : ℚ => algebraMap K F (algebraMap ℚ K q)) (A.divisor i)
  simp only [map_intCast,map_mul,map_neg,map_natCast] at he
  unfold Frame.weight residue
  simp only [map_sub,map_intCast]
  rw [he]
  have hn := P.hn
  field_simp
  <;> ring

variable {U W V Y : Type*} [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]

/-- U and W represent global sections of S(-B) and O(-B), respectively.
The extension condition is the divisorial criterion for a line bundle.
Ordinary charts have no twist along the exceptional family. -/
structure Sections (A : Atlas P a) (B : ICycle ι)
    (U W : Type*) [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] where
  one : U →ₗ[K] F × F
  two : W →ₗ[K] F
  detect : Function.Injective two
  exceptional : ∀ x i, (A.branch i).chart.regular (B i) (one x)
  elsewhere : ∀ x, ∀ C ∈ A.ordinary, C.regular 0 (one x)
  extend : ∀ h : F,
    (∀ i, (A.branch i).chart.top (B i) h ∈ (A.branch i).R) →
    (∀ C ∈ A.ordinary, C.top 0 h ∈ C.R) → ∃ w, two w = h

theorem Sections.differential (S : Sections A B U W) :
    ∃ d : U →ₗ[K] W, ∀ x, S.two (d x) = P.second (S.one x) := by
  have h : ∀ x, ∃ w, S.two w = P.second (S.one x) := fun x =>
    S.extend _ (fun i => (A.branch i).chart.second_regular _ _ (S.exceptional x i))
      (fun C hC => C.second_regular _ _ (S.elsewhere x C hC))
  choose d hd using h
  refine ⟨{ toFun := d
            map_add' := ?_
            map_smul' := ?_ },hd⟩
  · intro x y
    apply S.detect
    simp only [hd,map_add]
  · intro c x
    apply S.detect
    change S.two (d (c • x)) = S.two (c • d x)
    simp only [hd,map_smul]

/-- A representative of the coefficient of a section on Eᵢ, modulo x.
A K-linear choice of representatives suffices. The two congruences for
normal classes express the inclusion y ↦ (0,y) in the logarithmic basis.
The top congruence expresses detection at the generic point of Eᵢ. -/
structure Reduction (S : Sections A B U W) (i : ι)
    (r : U →ₗ[K] V) (s : W →ₗ[K] Y) (j : Y →ₗ[K] V) where
  value : Y →ₗ[K] F
  normal : ∀ x y, j y = r x →
    (A.branch i).chart.vanishes ((A.branch i).chart.left (B i) (S.one x)) ∧
    (A.branch i).chart.vanishes ((A.branch i).chart.right (B i) (S.one x) - value y)
  top : ∀ w y, (A.branch i).chart.vanishes
    ((A.branch i).chart.top (B i) (S.two w) - value y) ↔ s w = y

variable {S : Sections A B U W} {i : ι} {r : U →ₗ[K] V} {s : W →ₗ[K] Y} {j : Y →ₗ[K] V}

/-- The generic determinant frame represents the unit top section.
The same section is nonzero on every exceptional component. -/
theorem Sections.unit (S₀ : Sections A 0 U W) :
    ∃ w, S₀.two w = 1 := by
  apply S₀.extend
  · intro j
    change (A.branch j).chart.top 0 1 ∈ (A.branch j).R
    rw [A.det]
    exact (A.branch j).R.one_mem
  · intro C hC
    rw [A.ordinaryDet C hC]
    exact C.R.one_mem

theorem Reduction.unit_ne {S₀ : Sections A 0 U W} (H : Reduction S₀ i r s j)
    (w : W) (hw : S₀.two w = 1) : s w ≠ 0 := by
  intro h
  have hv := (H.top w 0).mpr h
  change (A.branch i).chart.vanishes ((A.branch i).chart.top 0 (S₀.two w) - H.value 0) at hv
  rw [hw,A.det,map_zero,sub_zero] at hv
  exact A.proper i hv

theorem Reduction.scalar [Algebra ℚ K] (H : Reduction S i r s j)
    (d : U →ₗ[K] W) (hd : ∀ x, S.two (d x) = P.second (S.one x))
    (x : U) (y : Y) (hy : j y = r x) :
    s (d x) = algebraMap ℚ K (residue a B i) • y := by
  obtain ⟨hz,hb⟩ := H.normal x y hy
  let C := (A.branch i).chart
  have hh := (A.branch i).adapted.residue (B i) (S.one x) (S.exceptional x i) hz
  have hc := hb.mul (C.weight_mem (B i))
  have h := hh.add hc
  change C.vanishes (C.top (B i) (P.second (S.one x)) -
    C.toFrame.weight (B i) * C.right (B i) (S.one x) +
    (C.right (B i) (S.one x) - H.value y) * C.toFrame.weight (B i)) at h
  have hw : C.toFrame.weight (B i) =
      algebraMap K F (algebraMap ℚ K (residue a B i)) := A.weight B i
  rw [mul_comm (_ - _) _,mul_sub,sub_add_sub_cancel,hw] at h
  apply (H.top _ _).mp
  rw [hd,map_smul,Algebra.smul_def]
  exact h

/-- Surjectivity of the normal inclusion on H⁰ is used only here.
In the geometric application it follows from the negative tangent degree. -/
theorem Reduction.square [Algebra ℚ K] (H : Reduction S i r s j) (hj : Function.Bijective j) :
    ∃ (d : U →ₗ[K] W) (v : V →ₗ[K] Y),
      (∀ x, v (r x) = s (d x)) ∧
      ∀ y, v (j y) = algebraMap ℚ K (residue a B i) • y := by
  obtain ⟨d,hd⟩ := S.differential
  let e := LinearEquiv.ofBijective j hj
  let c := algebraMap ℚ K (residue a B i)
  refine ⟨d,c • e.symm.toLinearMap,?_,?_⟩
  · intro x
    exact (H.scalar d hd x (e.symm (r x)) (e.apply_symm_apply _)).symm
  · intro y
    change c • e.symm (e y) = c • y
    rw [e.symm_apply_apply]

/-- The same restriction comparison with the actual coefficient-field
residue. It remains meaningful when no map from Q to K exists. -/
theorem Reduction.scalar_over (H : Reduction S i r s j)
    (d : U →ₗ[K] W) (hd : ∀ x, S.two (d x) = P.second (S.one x))
    (x : U) (y : Y) (hy : j y = r x) :
    s (d x) = A.weightScalar B i • y := by
  obtain ⟨hz,hb⟩ := H.normal x y hy
  let C := (A.branch i).chart
  have hh := (A.branch i).adapted.residue (B i) (S.one x) (S.exceptional x i) hz
  have hc := hb.mul (C.weight_mem (B i))
  have h := hh.add hc
  change C.vanishes (C.top (B i) (P.second (S.one x)) -
    C.toFrame.weight (B i) * C.right (B i) (S.one x) +
    (C.right (B i) (S.one x) - H.value y) * C.toFrame.weight (B i)) at h
  have hw : C.toFrame.weight (B i) =
      algebraMap K F (A.weightScalar B i) := A.weight_eq_map_weightScalar B i
  rw [mul_comm (_ - _) _,mul_sub,sub_add_sub_cancel,hw] at h
  apply (H.top _ _).mp
  rw [hd,map_smul,Algebra.smul_def]
  exact h

theorem Reduction.square_over (H : Reduction S i r s j) (hj : Function.Bijective j) :
    ∃ (d : U →ₗ[K] W) (v : V →ₗ[K] Y),
      (∀ x, v (r x) = s (d x)) ∧
      ∀ y, v (j y) = A.weightScalar B i • y := by
  obtain ⟨d,hd⟩ := S.differential
  let e := LinearEquiv.ofBijective j hj
  let c := A.weightScalar B i
  refine ⟨d,c • e.symm.toLinearMap,?_,?_⟩
  · intro x
    exact (H.scalar_over d hd x (e.symm (r x)) (e.apply_symm_apply _)).symm
  · intro y
    change c • e.symm (e y) = c • y
    rw [e.symm_apply_apply]

end QHD.Log

#print axioms QHD.Log.Atlas.weight
#print axioms QHD.Log.Sections.differential
#print axioms QHD.Log.Reduction.unit_ne
#print axioms QHD.Log.Reduction.scalar
#print axioms QHD.Log.Reduction.square
