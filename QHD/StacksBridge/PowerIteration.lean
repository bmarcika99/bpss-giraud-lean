import QHD.StacksBridge.InverseVolumes
import QHD.StacksBridge.DegreeZeroTwists

/-! # The corrected pluricanonical line

The dual of the ideal of T has local value 1/g. Dividing repeatedly
by the inverse volume multiplies this value by the local canonical
generator at every step. Adjunction makes the final class have degree
zero on every exceptional component.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F G L J : X.Modules}

open QHD.Log.Pluri QHD.Log.Divisorial
variable [IsProper f] [IsIntegral X] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V}
variable [NeZero (2 : K)] [Algebra K X.functionField]
variable [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
    (resolutionOver ρ f).relativeDifferentials 2]

theorem power_model (snc : D.transverse) (h : Coefficients ρ f)
    (d : PowerData K X.functionField M) (T : ICycle ι) (ht : 0 ≤ T) (n : ℕ) :
    ∃ L : X.Modules, ∃ a : InvertibleLine L, ∃ B : Model E V L,
      X.picardClass L a = D.divisors.cycleClass T + n •
        X.picardClass _ (Tangent.canonical_inv (resolutionOver ρ f)) ∧
      ∀ P : Piece E V, ∀ x : P.face.val, ∃ z, CanonicalAt h d.coordinates x.val z ∧
        HasValue h B P x (z ^ n / P.j (generator P.eqn T)) := by
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  let k := Tangent.canonical_inv (resolutionOver ρ f)
  obtain ⟨J,j,hj,⟨ev⟩⟩ := dual_exists k
  obtain ⟨A,u⟩ := inverse_model (h := h) (d := d) (a := k) (e := ev) E V
  induction n with
  | zero =>
    obtain ⟨b,hb⟩ := ideal_class D.divisors T ht
    obtain ⟨L,a,ha,⟨e⟩⟩ := dual_exists b
    obtain ⟨B,hB⟩ := quotient_model h b (unit_inv X) e (idealModel E V T)
      (scalarModel E V) (fun P x => ⟨_,ideal_value snc h T ht P x⟩)
    refine ⟨L,a,B,by rw [ha,hb,neg_neg,zero_smul,add_zero],?_⟩
    intro P x
    obtain ⟨z,hz,_⟩ := u P x
    refine ⟨z,hz,?_⟩
    rw [pow_zero]
    exact hB P x _ _ (ideal_value snc h T ht P x) (scalar_value h P x)
  | succ n ih =>
    obtain ⟨L,a,B,ha,v⟩ := ih
    obtain ⟨N,b,hb⟩ := representative (X := X) (X.picardClass L a - X.picardClass J j)
    obtain ⟨e⟩ := tensor_iso b j a (by rw [hb,sub_add_cancel])
    obtain ⟨C,hC⟩ := quotient_model h j a e A B (by
      intro P x
      obtain ⟨z,_,hz⟩ := u P x
      exact ⟨_,hz⟩)
    refine ⟨N,b,C,?_,?_⟩
    · rw [hb,ha,hj,sub_neg_eq_add,add_assoc,add_smul,one_smul]
    · intro P x
      obtain ⟨z,hz,ez⟩ := v P x
      obtain ⟨t,ht',et⟩ := u P x
      refine ⟨z,hz,?_⟩
      have q := hC P x _ _ (et.adjust (ht'.compare hz).inv) ez
      rw [div_eq_mul_inv _ (z⁻¹),inv_inv,div_mul_eq_mul_div,← pow_succ] at q
      exact q

def correction (M : Intersection ι) (extra : ℕ) : ICycle ι :=
  fun i => (M.logPower extra : ℤ) - M.logOrder extra i

theorem correction_eq (M : Intersection ι) (extra : ℕ) (i : ι) :
    (correction M extra i : ℚ) = (M.logPower extra : ℚ) * M.canonicalCycle i := by
  unfold correction
  rw [← neg_sub,Int.cast_neg,order_eq,neg_mul,neg_neg]

theorem correction_effective (hd : ∀ i, M.entry i i ≤ -2) (extra : ℕ) :
    0 ≤ correction M extra := by
  have hn := M.cone_nonneg M.canonicalCycle (by
    intro i
    rw [M.canonicalCycle_spec i]
    have hi : (M.entry i i : ℚ) ≤ -2 := by exact_mod_cast hd i
    linarith)
  intro i
  have hi : 0 ≤ (correction M extra i : ℚ) := by
    rw [correction_eq]
    exact mul_nonneg (Nat.cast_nonneg _) (hn i)
  change (0 : ℤ) ≤ correction M extra i
  exact_mod_cast hi

theorem correction_row (M : Intersection ι) (extra : ℕ) (i : ι) :
    M.irow (correction M extra) i = (M.logPower extra : ℤ) * (2 + M.entry i i) := by
  apply Int.cast_injective (α := ℚ)
  rw [← M.row_cast,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_two,
    ← M.canonicalCycle_spec i]
  unfold Intersection.row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [castCycle_apply,correction_eq]
  ring

theorem corrected_line_of_power_ne_zero (snc : D.transverse) (hd : ∀ i, M.entry i i ≤ -2)
    (h : Coefficients ρ f) (c : Coordinates K X.functionField) (extra : ℕ)
    (hp : (M.logPower extra : X.functionField) ≠ 0) :
    ∃ L : X.Modules, ∃ a : InvertibleLine L, ∃ B : Model E V L, ZeroDegree Y a ∧
      ∀ P : Piece E V, ∀ x : P.face.val, ∃ z, CanonicalAt h c x.val z ∧
        HasValue h B P x (z ^ M.logPower extra / P.j (generator P.eqn (correction M extra))) := by
  -- The change-of-basis formula uses only the ordered differentials.
  -- The coefficient 1 here fixes the reference volume and has no divisor condition.
  obtain ⟨L,a,B,ha,v⟩ := power_model snc h ⟨c,extra,1,one_ne_zero,hp⟩ _
    (correction_effective hd extra) (M.logPower extra)
  refine ⟨L,a,B,?_,v⟩
  intro i
  rw [ha,map_add,map_nsmul,D.divisors.degree_cycleClass,correction_row,
    D.divisors.canonical_degree (Tangent.canonical_inv (resolutionOver ρ f)),nsmul_eq_mul]
  ring


/-- Compatibility wrapper for the original characteristic-zero proof. -/
theorem corrected_line [CharZero K] (snc : D.transverse) (hd : ∀ i, M.entry i i ≤ -2)
    (h : Coefficients ρ f) (c : Coordinates K X.functionField) (extra : ℕ) :
    ∃ L : X.Modules, ∃ a : InvertibleLine L, ∃ B : Model E V L, ZeroDegree Y a ∧
      ∀ P : Piece E V, ∀ x : P.face.val, ∃ z, CanonicalAt h c x.val z ∧
        HasValue h B P x (z ^ M.logPower extra / P.j (generator P.eqn (correction M extra))) :=
  corrected_line_of_power_ne_zero snc hd h c extra
    (power_ne_zero_of_charZero (K := K) (M := M) extra)

end QHD.StacksBridge.OpenCech.Pluri
