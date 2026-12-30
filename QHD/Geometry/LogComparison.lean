import QHD.Geometry.CycleDimensions
import QHD.Numerical.ZeroDivisor
import QHD.Lattice.FinalWeights

/-!
The Euler characteristic of S on a restricted block is the sum of those of
L and O there. Consequently only the images of the three global restriction
maps enter a change of defect. This works also for 0 → E' and saves separate
evaluations of the two terms involving the number of ends.
-/

namespace QHD.Geometry
open QHD.Numerical QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def logDegree (M : Intersection ι) : ICycle ι := fun i => 2 - M.valency i

def shifted (M : Intersection ι) (z : RCycle ι) : RCycle ι :=
  logClass z - castCycle M.innerCycle

def beforeZeros (M : Intersection ι) (z : RCycle ι) : ICycle ι :=
  M.innerCycle + cutoff (shifted M z)

noncomputable def zeroBlock (M : Intersection ι) (z : RCycle ι) : ICycle ι :=
  afterZero (shifted M z) - cutoff (shifted M z)

theorem beforeZeros_nonneg (M : Intersection ι) (z : RCycle ι) :
    0 ≤ beforeZeros M z := add_nonneg (inner_nonneg M) (cutoff_nonneg _)

theorem zeroBlock_nonneg (M : Intersection ι) (z : RCycle ι) :
    0 ≤ zeroBlock M z := sub_nonneg.mpr (cutoff_le_afterZero _)

theorem end_of_zeros (M : Intersection ι) (z : RCycle ι) :
    beforeZeros M z + zeroBlock M z = M.maxFloorInner z := by
  calc
    _ = M.innerCycle + afterZero (shifted M z) := by unfold beforeZeros zeroBlock; abel
    _ = _ := zero_divisor_max_formula z M.innerCycle

namespace CycleDimensions

variable {M : Intersection ι} {O L S : CycleDimensions ι}

def defect (S L O : CycleDimensions ι) (B : ICycle ι) : ℤ := S.h B - L.h B - O.h B

/-- Additivity for all effective blocks is proved in the sheaf realization
from additivity on each successive component. -/
def AdditiveEuler (S L O : CycleDimensions ι) : Prop :=
  ∀ B D, 0 ≤ B → 0 ≤ D → S.chi B D = L.chi B D + O.chi B D

theorem defect_change (s : S.Valid) (l : L.Valid) (o : O.Valid)
    (e : AdditiveEuler S L O) {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    defect S L O (B + D) - defect S L O B =
      O.im B D + L.im B D - S.im B D := by
  have a := s.difference _ _ hB hD
  have b := l.difference _ _ hB hD
  have c := o.difference _ _ hB hD
  have d := e _ _ hB hD
  unfold defect
  omega

theorem defect_mono (s : S.Valid) (l : L.Valid) (o : O.Valid)
    (e : AdditiveEuler S L O) {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (r : S.im B D ≤ O.im B D) : defect S L O B ≤ defect S L O (B + D) := by
  have eq := defect_change s l o e hB hD
  have h := (l.bounds _ _ hB hD).1
  omega

/-- Restrict hypotheses to effective steps. The residue and permitted
inequality use the original coordinates, including E'. -/
def NonzeroImages (M : Intersection ι) (z : RCycle ι) (S O : CycleDimensions ι) : Prop :=
  ∀ B i, M.innerCycle ≤ B → M.Permitted (logClass z) B i →
    residue (logClass z) B i ≠ 0 → S.im B (basisCycle i) ≤ O.im B (basisCycle i)

/-! The bounded comparison is the main argument, in every characteristic. -/

def NonzeroImagesBelow (M : Intersection ι) (z : RCycle ι) (W : ICycle ι)
    (S O : CycleDimensions ι) : Prop :=
  ∀ B i, M.innerCycle ≤ B → M.Permitted (logClass z) B i →
    residue (logClass z) B i ≠ 0 → B i < W i →
      S.im B (basisCycle i) ≤ O.im B (basisCycle i)

theorem defect_along_bounded_path (s : S.Valid) (l : L.Valid) (o : O.Valid)
    (e : AdditiveEuler S L O) {z : RCycle ι} {W : ICycle ι}
    (r : NonzeroImagesBelow M z W S O)
    {p : ICycle ι → ι → Prop} {x y : ICycle ι} (path : UnitPath p x y)
    (hstep : ∀ D i, p D i → M.Permitted (shifted M z) D i ∧ residue (shifted M z) D i ≠ 0)
    (hx : 0 ≤ x) (hy : M.innerCycle + y ≤ W) :
    defect S L O (M.innerCycle + x) ≤ defect S L O (M.innerCycle + y) := by
  revert hx hy
  induction path with
  | nil => intro _ _; exact le_rfl
  | @cons x y i hi tail ih =>
    intro hx hy
    obtain ⟨hp, hn⟩ := hstep x i hi
    have hc : castCycle (M.innerCycle + x) - logClass z = castCycle x - shifted M z := by
      rw [castCycle_add]
      unfold shifted
      abel
    have hp' : M.Permitted (logClass z) (M.innerCycle + x) i := by
      unfold Permitted
      rw [hc]
      exact hp
    have hn' : residue (logClass z) (M.innerCycle + x) i ≠ 0 := by
      have hh := congrFun hc i
      change castCycle (M.innerCycle + x) i - logClass z i ≠ 0
      exact fun he => hn (hh.symm.trans he)
    have hb : M.innerCycle + bump x i ≤ W :=
      (add_le_add_right tail.increasing M.innerCycle).trans hy
    have hlt : (M.innerCycle + x) i < W i := by
      have he := hb i
      simp only [Pi.add_apply,bump_same] at he ⊢
      omega
    have hinc := r _ i (le_add_of_nonneg_right hx) hp' hn' hlt
    have h := defect_mono s l o e (add_nonneg (inner_nonneg M) hx) (basis_nonneg i) hinc
    rw [add_assoc, ← bump_eq_add_basis] at h
    exact h.trans (ih (hx.trans (le_bump x i)) hy)


theorem strict_log_comparison_bounded (s : S.Valid) (l : L.Valid) (o : O.Valid)
    (e : AdditiveEuler S L O) (oline : O.Line M 0) (rat : O.h 0 = 0)
    (unit : O.Constants) (hc : M.CutConnected) (hd : ∀ i, M.entry i i ≤ -2)
    (hn : ∃ i, 3 ≤ M.valency i) {z : RCycle ι} (hz : M.IsAnticanonical z)
    (hp : ∀ i, 0 < z i) {W : ICycle ι} (hw : M.LeastFeasible (logClass z) W)
    (initial : S.im 0 M.innerCycle = 0) (r : NonzeroImagesBelow M z W S O)
    (conormal : S.q0 (beforeZeros M z) (zeroBlock M z) ≤ O.q0 (beforeZeros M z) (zeroBlock M z))
    (terminal : S.h W ≤ L.h W + O.h W) : S.h 0 + 1 ≤ L.h 0 := by
  have hr := rational o oline rat unit
  obtain ⟨i,hi⟩ := hn
  have hn' : ∃ j, 3 ≤ M.valency j := ⟨i,hi⟩
  have hne : M.innerCycle ≠ 0 := by
    intro he
    have h2 : 2 ≤ M.valency i := by omega
    have he' := congrFun he i
    simp [innerCycle, h2] at he'
  have hnz : z ≠ 0 := by
    intro he
    have h := hp i
    simp [he] at h
  have hstart : defect S L O 0 + 1 ≤ defect S L O M.innerCycle := by
    have h := defect_change s l o e le_rfl (inner_nonneg M)
    rw [zero_add] at h
    have hu := unit _ (inner_nonneg M) hne
    have hl := (l.bounds 0 _ le_rfl (inner_nonneg M)).1
    omega
  obtain ⟨p,mid,q⟩ := M.log_ordered_sequence hc hz hp hnz hr hn' hw
  have hlast : M.innerCycle + (W - M.innerCycle) = W := by abel
  have hnegBound : M.innerCycle + cutoff (shifted M z) ≤ W := by
    exact (add_le_add_right (mid.increasing.trans q.increasing) M.innerCycle).trans hlast.le
  have hneg := defect_along_bounded_path s l o e r p
    (fun _ _ h => ⟨h.1, ne_of_lt h.2⟩) le_rfl hnegBound
  rw [add_zero] at hneg
  have hpos := defect_along_bounded_path s l o e r q
    (fun _ _ h => ⟨h.1, ne_of_gt h.2⟩) ((cutoff_nonneg _).trans (cutoff_le_afterZero _))
    hlast.le
  rw [show M.innerCycle + (W - M.innerCycle) = W by abel] at hpos
  have hvan : O.h (beforeZeros M z + zeroBlock M z) = 0 := by
    rw [end_of_zeros]
    exact max_floor_vanishing o oline rat unit hz hp hc (fun j _ => hd j) hn'
  have hfull := full_image o (beforeZeros_nonneg M z) (zeroBlock_nonneg M z) hvan
  have him : S.im (beforeZeros M z) (zeroBlock M z) ≤ O.im (beforeZeros M z) (zeroBlock M z) := by
    rw [hfull]
    exact (s.bounds _ _ (beforeZeros_nonneg M z) (zeroBlock_nonneg M z)).2.1.trans
      (Int.ofNat_le.mpr conormal)
  have hmid := defect_mono s l o e (beforeZeros_nonneg M z) (zeroBlock_nonneg M z) him
  have hh : beforeZeros M z + zeroBlock M z = M.innerCycle + afterZero (shifted M z) := by
    unfold beforeZeros zeroBlock
    abel
  rw [hh] at hmid
  have htot : defect S L O 0 + 1 ≤ defect S L O W :=
    hstart.trans (hneg.trans (hmid.trans hpos))
  unfold defect at htot
  omega


open QHD.Lattice

theorem abc_obstruction_bound_bounded {k : Kind} {g : Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (s : S.Valid) (l : L.Valid) (o : O.Valid) (e : AdditiveEuler S L O)
    (oline : O.Line M 0) (lline : L.Line M (logDegree M))
    (rat : O.h 0 = 0) (unit : O.Constants)
    (hc : M.CutConnected) (hn : ∃ i, 3 ≤ M.valency i)
    (initial : S.im 0 M.innerCycle = 0)
    {z : RCycle ι} (hz : M.IsAnticanonical z)
    {W : ICycle ι} (hw : M.LeastFeasible (logClass z) W)
    (images : NonzeroImagesBelow M z W S O)
    (conormal : S.q0 (beforeZeros M z) (zeroBlock M z) ≤
      O.q0 (beforeZeros M z) (zeroBlock M z))
    (terminal : (∀ i, 0 < residue (logClass z) W i) → S.h W ≤ L.h W + O.h W) :
    S.h 0 + M.matrixFramingSum ≤ 0 := by
  obtain ⟨hd,hs⟩ := abc_diagonal_bounds b R
  have hp := M.anticanonical_pos hz hc hd hs
  have hW := M.log_feasible_nonneg hp hw.1
  have hr := rational o oline rat unit
  have hnz : z ≠ 0 := by
    obtain ⟨i,_⟩ := hn
    intro he
    have h := hp i
    simp [he] at h
  have hres : ∀ i, 0 < residue (logClass z) W i := by
    have hne : castCycle W - logClass z ≠ 0 := by
      intro he
      apply M.anticanonical_nonintegral hz hr (fun i => (hp i).le) hnz
      refine ⟨W + reducedCycle, ?_⟩
      rw [castCycle_add, sub_eq_zero.mp he]
      funext i
      simp [logClass, reducedCycle]
    exact M.cone_strict hc _ hw.1 hne
  have deg : ∀ i, M.row (logClass z) i = (logDegree M i : ℚ) := by
    intro i
    rw [M.logClass_row hz]
    simp [logDegree]
  have hg := (giraud l lline hr deg hw hW).2
  unfold logDegree at hg
  rw [M.eulerTwice_log_degree, neg_neg] at hg
  exact abc_matrix_technical b R W _ _ hg
    (strict_log_comparison_bounded s l o e oline rat unit hc hd hn hz hp hw initial
      images conormal (terminal hres))

theorem defect_along_path (s : S.Valid) (l : L.Valid) (o : O.Valid)
    (e : AdditiveEuler S L O) {z : RCycle ι} (r : NonzeroImages M z S O)
    {p : ICycle ι → ι → Prop} {x y : ICycle ι} (path : UnitPath p x y)
    (hstep : ∀ D i, p D i → M.Permitted (shifted M z) D i ∧ residue (shifted M z) D i ≠ 0)
    (hx : 0 ≤ x) :
    defect S L O (M.innerCycle + x) ≤ defect S L O (M.innerCycle + y) := by
  exact defect_along_bounded_path s l o e (z := z) (W := M.innerCycle + y)
    (fun B i hB hp hn _ => r B i hB hp hn) path hstep hx le_rfl

/-- The unrestricted nonzero-image hypothesis implies the bounded comparison. -/
theorem strict_log_comparison (s : S.Valid) (l : L.Valid) (o : O.Valid)
    (e : AdditiveEuler S L O) (oline : O.Line M 0) (rat : O.h 0 = 0)
    (unit : O.Constants) (hc : M.CutConnected) (hd : ∀ i, M.entry i i ≤ -2)
    (hn : ∃ i, 3 ≤ M.valency i) {z : RCycle ι} (hz : M.IsAnticanonical z)
    (hp : ∀ i, 0 < z i) {W : ICycle ι} (hw : M.LeastFeasible (logClass z) W)
    (initial : S.im 0 M.innerCycle = 0) (r : NonzeroImages M z S O)
    (conormal : S.q0 (beforeZeros M z) (zeroBlock M z) ≤ O.q0 (beforeZeros M z) (zeroBlock M z))
    (terminal : S.h W ≤ L.h W + O.h W) : S.h 0 + 1 ≤ L.h 0 := by
  exact strict_log_comparison_bounded s l o e oline rat unit hc hd hn hz hp hw initial
    (fun B i hB hp' hn' _ => r B i hB hp' hn') conormal terminal

/-- Compatibility interface: choose the Giraud cycle and apply the bounded proof. -/
theorem abc_obstruction_bound {k : Kind} {g : Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (s : S.Valid) (l : L.Valid) (o : O.Valid) (e : AdditiveEuler S L O)
    (oline : O.Line M 0) (lline : L.Line M (logDegree M))
    (rat : O.h 0 = 0) (unit : O.Constants)
    (hc : M.CutConnected) (hn : ∃ i, 3 ≤ M.valency i)
    (initial : S.im 0 M.innerCycle = 0)
    (images : ∀ z, M.IsAnticanonical z → NonzeroImages M z S O)
    (conormal : ∀ z, M.IsAnticanonical z →
      S.q0 (beforeZeros M z) (zeroBlock M z) ≤ O.q0 (beforeZeros M z) (zeroBlock M z))
    (terminal : ∀ z W, M.IsAnticanonical z → M.LeastFeasible (logClass z) W →
      (∀ i, 0 < residue (logClass z) W i) → S.h W ≤ L.h W + O.h W) :
    S.h 0 + M.matrixFramingSum ≤ 0 := by
  obtain ⟨z,hz⟩ := M.anticanonical_exists
  obtain ⟨W,hw,_⟩ := M.giraud_exists (logClass z)
  exact abc_obstruction_bound_bounded b R s l o e oline lline rat unit hc hn initial hz hw
    (fun B i hB hp hn _ => images z hz B i hB hp hn)
    (conormal z hz) (terminal z W hz hw)

end CycleDimensions
end QHD.Geometry

#print axioms QHD.Geometry.CycleDimensions.defect_change
#print axioms QHD.Geometry.CycleDimensions.strict_log_comparison
#print axioms QHD.Geometry.CycleDimensions.abc_obstruction_bound
