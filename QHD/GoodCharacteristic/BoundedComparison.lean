import QHD.Geometry.LogComparison

/-! # The Giraud comparison needs only steps below the chosen terminal cycle

The original characteristic-zero comparison takes nonzero images at every
permitted effective step. Here we retain the upper bound along each of
the two nonzero-residue paths, as required by a finite arithmetic certificate.
-/

namespace QHD.Geometry.CycleDimensions
open QHD.Numerical QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Intersection ι} {S L O : CycleDimensions ι}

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


end QHD.Geometry.CycleDimensions
