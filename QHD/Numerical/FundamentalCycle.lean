import QHD.Numerical.CycleEuler

/-! # The fundamental cycle test for rationality

Start with any component and keep adding components of positive
intersection. The resulting cycle Z is independent of the choices.
Its arithmetic genus is zero exactly when the graph is rational.
-/

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Intersection ι)

/-- The least nonzero integral anti-nef cycle. Effectivity follows
from the maximum principle for the intersection matrix. -/
def IsFundamental (Z : ICycle ι) : Prop :=
  M.Feasible 0 Z ∧ Z ≠ 0 ∧ ∀ T, M.Feasible 0 T → T ≠ 0 → Z ≤ T

theorem positive_of_antinef (hc : M.CutConnected) {T : ICycle ι}
    (ht : M.Feasible 0 T) (hn : T ≠ 0) : ∀ i, 1 ≤ T i := by
  have ha : ∀ i, M.row (castCycle T) i ≤ 0 := by
    intro i
    simpa only [sub_zero] using ht i
  have he : castCycle T ≠ 0 := by
    intro e
    apply hn
    funext j
    have hj : (T j : ℚ) = 0 := congrFun e j
    change T j = 0
    exact_mod_cast hj
  intro i
  have h : (0 : ℚ) < (T i : ℚ) := M.cone_strict hc _ ha he i
  have h' : (0 : ℤ) < T i := by exact_mod_cast h
  omega

theorem basis_le_antinef (hc : M.CutConnected) (i : ι) {T : ICycle ι}
    (ht : M.Feasible 0 T) (hn : T ≠ 0) : basisCycle i ≤ T := by
  intro j
  have h := M.positive_of_antinef hc ht hn j
  by_cases e : j = i
  · subst j
    exact (basisCycle_same i).le.trans h
  · calc
      basisCycle i j = 0 := basisCycle_other e
      _ ≤ 1 := by decide
      _ ≤ T j := h

theorem fundamental_of_path (hc : M.CutConnected) {i : ι} {Z : ICycle ι}
    (path : UnitPath (M.Permitted 0) (basisCycle i) Z)
    (stop : M.Feasible 0 Z) : M.IsFundamental Z := by
  refine ⟨stop, ?_, fun T ht hn =>
    M.path_le_feasible path ht (M.basis_le_antinef hc i ht hn)⟩
  intro he
  have h : basisCycle i i ≤ Z i := path.increasing i
  have hz : Z i = 0 := congrFun he i
  have hbad : (1 : ℤ) ≤ 0 := calc
    1 = basisCycle i i := (basisCycle_same i).symm
    _ ≤ Z i := h
    _ = 0 := hz
  exact (by decide : ¬ (1 : ℤ) ≤ 0) hbad

/-- Existence includes a finite computation sequence from any chosen
vertex. An integral upper bound is obtained by solving M b = -1 and
applying the rounding bound for Giraud's algorithm. -/
theorem fundamental_exists (hc : M.CutConnected) (i : ι) :
    ∃ Z, M.IsFundamental Z ∧ UnitPath (M.Permitted 0) (basisCycle i) Z := by
  obtain ⟨b,hb⟩ := M.row_surjective (fun _ => -1)
  obtain ⟨U,hu⟩ := M.feasible_bound_exists b
  have hneg : ∀ j, M.row (castCycle U) j ≤ -1 := by
    intro j
    have hj := hu j
    rw [M.row_sub, show M.row b j = -1 from congrFun hb j] at hj
    exact sub_nonpos.mp hj
  have hf : M.Feasible 0 U := by
    intro j
    rw [sub_zero]
    exact (hneg j).trans (by norm_num)
  have hn : U ≠ 0 := by
    intro e
    have h := hneg i
    have hz : castCycle (0 : ICycle ι) = 0 := by
      funext j
      simp [castCycle]
    rw [e, hz, M.row_zero] at h
    norm_num at h
  have step : ∀ T, basisCycle i ≤ T → T ≤ U → ¬ M.Feasible 0 T →
      ∃ j, M.Permitted 0 T j ∧ bump T j ≤ U := by
    intro T _ ht h
    obtain ⟨j,hj⟩ := M.exists_permitted_of_not_feasible 0 T h
    exact ⟨j,hj,bump_le ht (M.permitted_lt hf ht hj)⟩
  obtain ⟨Z,path,stop,_⟩ := bounded_path (M.Permitted 0) (M.Feasible 0)
    (basisCycle i) U step (basisCycle i) le_rfl (M.basis_le_antinef hc i hf hn)
  exact ⟨Z,M.fundamental_of_path hc path stop,path⟩

theorem fundamental_unique {Z T : ICycle ι} (hz : M.IsFundamental Z)
    (ht : M.IsFundamental T) : Z = T :=
  le_antisymm (hz.2.2 T ht.1 ht.2.1) (ht.2.2 Z hz.1 hz.2.1)

/-- The adjunction expression increases by a nonnegative even number
along a path of positive intersections. -/
theorem canonical_along_path {B Z : ICycle ι} (path : UnitPath (M.Permitted 0) B Z) :
    ∃ n : ℕ, M.canonicalExpression Z = M.canonicalExpression B + 2 * (n : ℤ) := by
  induction path with
  | nil x => exact ⟨0, by simp⟩
  | @cons x z i hi _ ih =>
    obtain ⟨n,hn⟩ := ih
    change 0 < M.row (castCycle x - 0) i at hi
    rw [sub_zero, M.row_cast] at hi
    have hp : 0 < M.irow x i := by exact_mod_cast hi
    rw [M.canonicalExpression_bump] at hn
    exact ⟨n + (M.irow x i - 1).toNat, by omega⟩

/-- Every nonzero subcycle can itself be grown to the fundamental cycle. -/
theorem subcycle_to_fundamental {Z D : ICycle ι} (hz : M.IsFundamental Z)
    (hd : 0 ≤ D) (hn : D ≠ 0) (hle : D ≤ Z) :
    UnitPath (M.Permitted 0) D Z := by
  refine path_to_target (M.Permitted 0) D Z ?_ hle
  intro T hl ht he
  have hnf : ¬ M.Feasible 0 T := by
    intro hf
    have hne : T ≠ 0 := by
      intro h
      rw [h] at hl
      exact hn (le_antisymm hl hd)
    exact he (le_antisymm ht (hz.2.2 T hf hne))
  obtain ⟨j,hj⟩ := M.exists_permitted_of_not_feasible 0 T hnf
  exact ⟨j,hj,bump_le ht (M.permitted_lt hz.1 ht hj)⟩

theorem canonical_fundamental {Z : ICycle ι} (hc : M.CutConnected)
    (hz : M.IsFundamental Z) :
    ∃ n : ℕ, M.canonicalExpression Z = -2 + 2 * (n : ℤ) := by
  have hex : ∃ i, Z i ≠ 0 := by
    by_contra h
    apply hz.2.1
    funext j
    by_contra hne
    exact h ⟨j,hne⟩
  obtain ⟨i,_⟩ := hex
  obtain ⟨T,ht,path⟩ := M.fundamental_exists hc i
  have e := M.fundamental_unique hz ht
  have h : M.canonicalExpression (basisCycle i) = -2 := by
    have h₀ := M.canonicalExpression_bump 0 i
    rw [bump_eq_add_basis, zero_add] at h₀
    have he : M.canonicalExpression 0 = 0 := by simp [canonicalExpression]
    have hi : M.irow 0 i = 0 := by simp [irow]
    rw [he, hi] at h₀
    omega
  rw [e]
  simpa only [h] using M.canonical_along_path path

theorem canonicalExpression_add (B C : ICycle ι) :
    M.canonicalExpression (B+C) = M.canonicalExpression B + M.canonicalExpression C +
      2 * M.pairing C B := by
  have h : ∀ d : ICycle ι, degreeSum (B+C) d = degreeSum B d + degreeSum C d := by
    intro d
    simp [degreeSum, add_mul, Finset.sum_add_distrib]
  rw [M.canonicalExpression_eq, M.canonicalExpression_eq B, M.canonicalExpression_eq C,
    M.pairing_add_left, M.pairing_add_right B, M.pairing_add_right C, M.pairing_symm B C, h]
  ring

/-- Split D into B = min(D,Z) and the remaining cycle. Wherever the
remainder is positive, B has the same diagonal coefficient as Z. -/
theorem clipped_pairing {Z D B : ICycle ι} (hz : M.Feasible 0 Z)
    (hb : ∀ i, B i = min (D i) (Z i)) : M.pairing (D-B) B ≤ 0 := by
  unfold pairing
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : D i ≤ Z i
  · simp only [Pi.sub_apply, hb i, min_eq_left hi, sub_self, zero_mul, le_refl]
  · have hzi := le_of_not_ge hi
    have he : B i = Z i := (hb i).trans (min_eq_right hzi)
    have hle : ∀ j, (castCycle B) j ≤ (castCycle Z) j := by
      intro j
      have hj : B j ≤ Z j := (hb j).le.trans (min_le_right _ _)
      change (B j : ℚ) ≤ (Z j : ℚ)
      exact_mod_cast hj
    have hrow := M.row_le_of_eq (i := i) hle (by simp only [castCycle_apply, he])
    have hn := hz i
    rw [sub_zero] at hn
    have h : M.row (castCycle B) i ≤ 0 := hrow.trans hn
    rw [M.row_cast] at h
    apply mul_nonpos_of_nonneg_of_nonpos
    · rw [Pi.sub_apply, he]
      exact sub_nonneg.mpr hzi
    · exact_mod_cast h

/-- Extend the adjunction bound below Z to arbitrary multiplicities.
Each clipping lowers the maximum coefficient of a nonzero cycle. -/
theorem rational_of_fundamental (hc : M.CutConnected) {Z : ICycle ι}
    (hz : M.IsFundamental Z) (hgen : M.canonicalExpression Z ≤ -2) :
    M.RationalNumerical := by
  have hp := M.positive_of_antinef hc hz.1 hz.2.1
  have aux : ∀ n : ℕ, ∀ D : ICycle ι, 0 ≤ D → D ≠ 0 →
      (∀ i, D i ≤ (n : ℤ)) → M.canonicalExpression D ≤ -2 := by
    intro n
    induction n with
    | zero =>
      intro D hd hn hm
      exact False.elim (hn (le_antisymm (fun i => hm i) hd))
    | succ n ih =>
      intro D hd hn hm
      let B : ICycle ι := fun i => min (D i) (Z i)
      have hb : ∀ i, B i = min (D i) (Z i) := fun _ => rfl
      have hb₀ : 0 ≤ B := by
        intro i
        exact le_min (hd i) (le_trans (by norm_num : (0 : ℤ) ≤ 1) (hp i))
      have hbne : B ≠ 0 := by
        intro e
        apply hn
        funext i
        have h : min (D i) (Z i) = 0 := congrFun e i
        have h₀ : 0 ≤ D i := hd i
        change D i = 0
        have hi := hp i
        omega
      have path := M.subcycle_to_fundamental hz hb₀ hbne (fun i => min_le_right (D i) (Z i))
      obtain ⟨m,he⟩ := M.canonical_along_path path
      have hB : M.canonicalExpression B ≤ -2 := by omega
      have hle : B ≤ D := fun i => min_le_left (D i) (Z i)
      have hc₀ : 0 ≤ D - B := sub_nonneg.mpr hle
      have hc' : M.canonicalExpression (D-B) ≤ 0 := by
        by_cases e : D-B = 0
        · rw [e]
          simp [canonicalExpression]
        · refine (ih (D-B) hc₀ e ?_).trans (by norm_num)
          intro i
          rw [Pi.sub_apply, hb]
          have hi := hp i
          have hmax := hm i
          omega
      have hpair := M.clipped_pairing (D := D) (B := B) hz.1 hb
      have hadd := M.canonicalExpression_add B (D-B)
      rw [show B + (D-B) = D by abel] at hadd
      omega
  intro D hd hn
  apply aux (mass D).toNat D hd hn
  intro i
  have h : D i ≤ mass D :=
    Finset.single_le_sum (f := D) (fun j _ => hd j) (Finset.mem_univ i)
  omega

theorem rational_iff_fundamental (hc : M.CutConnected) {Z : ICycle ι}
    (hz : M.IsFundamental Z) :
    M.RationalNumerical ↔ M.canonicalExpression Z = -2 := by
  constructor
  · intro hr
    have heff : 0 ≤ Z := fun i => le_trans (by norm_num : (0 : ℤ) ≤ 1)
      (M.positive_of_antinef hc hz.1 hz.2.1 i)
    have h := hr Z heff hz.2.1
    obtain ⟨n,hn⟩ := M.canonical_fundamental hc hz
    omega
  · exact fun h => M.rational_of_fundamental hc hz h.le

/-- A certificate for a particular graph consists of a finite path,
its stopping test, and one integer equality at the endpoint. -/
theorem rational_iff_path (hc : M.CutConnected) {i : ι} {Z : ICycle ι}
    (path : UnitPath (M.Permitted 0) (basisCycle i) Z) (stop : M.Feasible 0 Z) :
    M.RationalNumerical ↔ M.canonicalExpression Z = -2 :=
  M.rational_iff_fundamental hc (M.fundamental_of_path hc path stop)

/-- Check a proposed sequence of added components, using integer
arithmetic only. A successful computation returns twice the arithmetic
genus minus two. An illegal step or a premature stop returns none. -/
def runLaufer (M : Intersection ι) : ICycle ι → List ι → Option ℤ
  | B, [] =>
    if ∀ i, M.irow B i ≤ 0 then some (M.canonicalExpression B) else none
  | B, i :: rest =>
    if 0 < M.irow B i then runLaufer M (bump B i) rest else none

theorem runLaufer_sound {B : ICycle ι} {steps : List ι} {v : ℤ}
    (h : M.runLaufer B steps = some v) :
    ∃ Z, UnitPath (M.Permitted 0) B Z ∧ M.Feasible 0 Z ∧ M.canonicalExpression Z = v := by
  induction steps generalizing B with
  | nil =>
    rw [runLaufer] at h
    split at h
    · rename_i hs
      refine ⟨B, .nil B, ?_, Option.some.inj h⟩
      intro i
      rw [sub_zero, M.row_cast]
      exact_mod_cast hs i
    · cases h
  | cons i rest ih =>
    rw [runLaufer] at h
    split at h
    · rename_i hi
      obtain ⟨Z,path,stop,he⟩ := ih (B := bump B i) h
      refine ⟨Z, .cons i ?_ path, stop, he⟩
      unfold Permitted
      rw [sub_zero, M.row_cast]
      exact_mod_cast hi
    · cases h

theorem runLaufer_complete {B Z : ICycle ι} (path : UnitPath (M.Permitted 0) B Z)
    (stop : M.Feasible 0 Z) :
    ∃ steps, M.runLaufer B steps = some (M.canonicalExpression Z) := by
  revert stop
  induction path with
  | nil x =>
    intro hs
    have h : ∀ i, M.irow x i ≤ 0 := by
      intro i
      have hi := hs i
      rw [sub_zero, M.row_cast] at hi
      exact_mod_cast hi
    exact ⟨[], by rw [runLaufer, if_pos h]⟩
  | @cons x z i hi _ ih =>
    intro hs
    obtain ⟨steps,he⟩ := ih hs
    unfold Permitted at hi
    rw [sub_zero, M.row_cast] at hi
    have h : 0 < M.irow x i := by exact_mod_cast hi
    exact ⟨i :: steps, by rw [runLaufer, if_pos h, he]⟩

theorem runLaufer_exists (hc : M.CutConnected) (i : ι) :
    ∃ steps v, M.runLaufer (basisCycle i) steps = some v := by
  obtain ⟨Z,hz,path⟩ := M.fundamental_exists hc i
  obtain ⟨steps,he⟩ := M.runLaufer_complete path hz.1
  exact ⟨steps,M.canonicalExpression Z,he⟩

/-- After a successful computation, the returned integer decides both
the rational and the nonrational case. -/
theorem rational_iff_runLaufer (hc : M.CutConnected) {i : ι} {steps : List ι} {v : ℤ}
    (h : M.runLaufer (basisCycle i) steps = some v) :
    M.RationalNumerical ↔ v = -2 := by
  obtain ⟨Z,path,stop,he⟩ := M.runLaufer_sound h
  rw [← he]
  exact M.rational_iff_path hc path stop

end QHD.Numerical.Intersection

#print axioms QHD.Numerical.Intersection.fundamental_exists
#print axioms QHD.Numerical.Intersection.fundamental_unique
#print axioms QHD.Numerical.Intersection.rational_iff_fundamental
#print axioms QHD.Numerical.Intersection.rational_iff_path
#print axioms QHD.Numerical.Intersection.runLaufer_exists
#print axioms QHD.Numerical.Intersection.rational_iff_runLaufer
