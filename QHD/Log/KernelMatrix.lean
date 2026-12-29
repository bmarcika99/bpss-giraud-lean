import QHD.Log.GenericDerivations
import QHD.Log.IntegralLogRows

/-! # The finite matrix on the kernel of the normal derivative

The columns are lifted through the kernel inclusion. The coefficients
of the logarithmic rows are exact quotients in the affine ring. Applying
a derivation to functions detects the reconstruction on both sides.
-/

noncomputable section

universe u v w

namespace QHD.Log.AffineNormal
open QHD.Numerical

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K R T N S : Type u} [Field K] [CommRing R] [Algebra K R] [IsDomain R]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]
    [AddCommGroup S] [Module R S] {D : AffineNormal ι K R T N}
    [Algebra ℚ K] [CharZero K] {H : Type w} [Field H] [Algebra K H]
    {j : R →+* H} {d : PowerData K H M} {B : ParameterAtlas d} {V : Places B.atlas}

theorem divide_linear (f : S →ₗ[R] R) {a : R} (ha : a ≠ 0)
    (div : ∀ x, a ∣ f x) : ∃ g : S →ₗ[R] R, ∀ x, f x = a * g x := by
  have h (x : S) : ∃ b, f x = a * b := div x
  choose g hg using h
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ },hg⟩
  · intro x y
    apply mul_left_cancel₀ ha
    rw [mul_add,← hg,← hg,← hg,map_add]
  · intro b x
    apply mul_left_cancel₀ ha
    change a * g (b • x) = a * (b * g x)
    rw [← hg,map_smul,smul_eq_mul,hg x,mul_left_comm]

theorem coefficients_exist (inc : S →ₗ[R] T) (ex : Function.Exact inc D.normal)
    (s : CotangentSplitting D.fields) (P : Plane K H) (nz : ∀ i, j (D.x i) ≠ 0) :
    ∃ c : Fin s.size ⊕ ι → (S →ₗ[R] R), ∀ (x : S) (y : H × H),
      (∀ z, j (D.fields (inc x) z) = P.action y (j z)) →
      ∀ t, j (c t x) = NormalLift.dual s P j t y := by
  have div (i : ι) (x : S) : D.x i ∣ (D.value (D.x i)).comp inc x :=
    (D.kernel _).mp ((ex _).mpr ⟨x,rfl⟩) i
  have ne (i : ι) : D.x i ≠ 0 := fun h => nz i (by rw [h,map_zero])
  choose q hq using fun i => divide_linear _ (ne i) (div i)
  refine ⟨Sum.elim (fun k => (D.value (s.z k)).comp inc) q,?_⟩
  rintro x y act (k|i)
  · change j (D.fields (inc x) (s.z k)) = P.atFunction (j (s.z k)) y
    rw [Plane.atFunction_apply,act]
  · have eq : D.fields (inc x) (D.x i) = D.x i * q i x := hq i x
    change j (q i x) = logarithmicDual P (j (D.x i)) y
    rw [logarithmicDual_apply,← act,eq,map_mul,inv_mul_cancel_left₀ (nz i)]

namespace NormalLift
variable (l : NormalLift D) (s : CotangentSplitting D.fields)

theorem reconstruct (inc : S →ₗ[R] T) (mono : Function.Injective inc)
    (faithful : Function.Injective D.fields)
    (hj : Function.Injective j) (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (nz : ∀ i, j (D.x i) ≠ 0) (P : Plane K H)
    (col : Fin s.size ⊕ ι → S) (hc : ∀ t, inc (col t) = l.column s t)
    (c : Fin s.size ⊕ ι → (S →ₗ[R] R)) (x : S) (y : H × H)
    (act : ∀ z, j (D.fields (inc x) z) = P.action y (j z))
    (eq : ∀ t, j (c t x) = dual s P j t y) :
    (∑ t, c t x • col t) = x := by
  apply mono
  apply faithful
  apply Derivation.ext
  intro b
  apply hj
  change j (D.value b (inc (∑ t, c t x • col t))) = j (D.fields (inc x) b)
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,hc,eq,act]
  exact l.expansion s P base nz y b

theorem expand (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (nz : ∀ i, j (D.x i) ≠ 0) (v : Fin s.size ⊕ ι → H × H)
    (act : ∀ t z, j (D.fields (l.column s t) z) = d.plane.action (v t) (j z))
    (y : H × H) : (∑ t, dual s d.plane j t y • v t) = y := by
  apply d.coordinates.vector_ext (hn := d.hn) (hf := d.nonzero) fr
  intro b
  rw [← Plane.atFunction_apply,map_sum]
  simp only [map_smul,smul_eq_mul,Plane.atFunction_apply,← act]
  exact l.expansion s d.plane base nz y b

end NormalLift

namespace LocalEquations
variable (L : D.LocalEquations (B := B) V j)

include L in
theorem matrix [Module.Finite R (KaehlerDifferential K R)]
    [Module.Projective R (KaehlerDifferential K R)]
    (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (fields : Function.Bijective D.fields) (onto : Function.Surjective D.normal)
    (inc : S →ₗ[R] T) (mono : Function.Injective inc) (ex : Function.Exact inc D.normal) :
    ∃ m : V.FrameMatrix j S (Rows.fields d.plane), D.MatchesColumns inc m := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  have hj : Function.Injective j := IsFractionRing.injective R H
  obtain ⟨s⟩ := CotangentSplitting.exists_of_projective fields.2
  obtain ⟨l⟩ := normalLift_of_surjective onto
  let I := Fin s.size ⊕ ι
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have represents (x : T) : ∃ y, ∀ z, j (D.fields x z) = d.plane.action y (j z) :=
    d.coordinates.exists_vector (hn := d.hn) (hf := d.nonzero) fr base (D.fields x)
  choose col hc using fun t => (ex _).mp (l.column_log s t)
  choose v hv using fun t => represents (l.column s t)
  obtain ⟨c,he⟩ := coefficients_exist inc ex s d.plane L.nonzero
  have agree (t : I) := he (col t) (v t) (by intro z; rw [hc]; exact hv t z)
  have recOn (x : S) : (∑ t, c t x • col t) = x := by
    obtain ⟨y,hy⟩ := represents (inc x)
    exact l.reconstruct s inc mono fields.1 hj base L.nonzero d.plane col hc c x y hy
      (he x y hy)
  refine ⟨{ size := Fintype.card I
            col := fun t => col (e t)
            coeff := fun t => c (e t)
            reconstruct := fun x => (e.sum_comp (fun t => c t x • col t)).trans (recOn x)
            vec := fun t => v (e t)
            row := fun t => NormalLift.dual s d.plane j (e t)
            expand := fun y => (e.sum_comp
              (fun t => NormalLift.dual s d.plane j t y • v t)).trans
                (l.expand s fr base L.nonzero v hv y)
            agree := fun k t => agree (e t) (e k)
            forward := ?_
            backward := fun p t => L.integral s p (e t) },?_⟩
  · intro p b t
    have h := L.regular (l.column_log s (e t)) (hv (e t)) p
    cases b
    · exact h.2
    · exact h.1
  · intro t z
    change j (D.fields (inc (col (e t))) z) = d.plane.action (v (e t)) (j z)
    rw [hc,hv]

end LocalEquations
end QHD.Log.AffineNormal

#print axioms QHD.Log.AffineNormal.divide_linear
#print axioms QHD.Log.AffineNormal.coefficients_exist
#print axioms QHD.Log.AffineNormal.NormalLift.reconstruct
#print axioms QHD.Log.AffineNormal.NormalLift.expand
#print axioms QHD.Log.AffineNormal.LocalEquations.matrix
