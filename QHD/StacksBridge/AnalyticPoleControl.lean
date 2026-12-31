import QHD.StacksBridge.AnalyticTensorComparison

/-! # A common pole bound for the coefficients of global analytic sections

Let U carry a regular frame. Choose a second affine frame on T, which
may meet the boundary of U. For every principal open D(d) in T contained
in U, multiplication by a fixed power of d extends a chosen coefficient
from D(d) to T. The exponent works for *all* global holomorphic sections.
It comes from one row of the regular transition matrix.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

section Algebra

variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module A M] {n : ℕ}

theorem frame_coordinate_change (u v : Fin n → M) (hu : Function.Bijective (frameMap A u))
    (g : Fin n → Fin n → A) (hg : ∀ j, frameMap A u (g j) = v j)
    (c b : Fin n → A) (e : frameMap A u c = frameMap A v b) (i : Fin n) :
    c i = ∑ j, b j * g j i := by
  have hc : c = ∑ j, b j • g j := by
    apply hu.1
    rw [e, map_sum]
    change (∑ j, b j • v j) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hg]
  rw [hc, Finset.sum_apply] <;> rfl

theorem clear_coefficient_row (σ : A →+* B) (d : A) (g : Fin n → B)
    (hg : ∀ i, ∃ (m : ℕ) (b : A), g i * σ d ^ m = σ b) :
    ∃ m : ℕ, ∀ c : Fin n → A, ∃ b : A,
      (∑ j, σ (c j) * g j) * σ d ^ m = σ b := by
  choose k a ha using hg
  let m := Finset.univ.sup k
  let t (j : Fin n) := a j * d ^ (m - k j)
  have ht (j : Fin n) : g j * σ d ^ m = σ (t j) := by
    have le : k j ≤ m := Finset.le_sup (f := k) (Finset.mem_univ j)
    have eq : k j + (m - k j) = m := by omega
    unfold t
    rw [map_mul, map_pow, ← ha j, mul_assoc, ← pow_add, eq]
  refine ⟨m, fun c => ⟨∑ j, c j * t j, ?_⟩⟩
  rw [Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc, ht]

end Algebra

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directForms f R)
  {U W : Y.Opens} {D : Opens V} {n : ℕ}

theorem affine_regularFrame (hF :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n) (y : Y) :
    ∃ T : Y.Opens, IsAffineOpen T ∧ y ∈ T ∧ ∃ t : Fin n → Γ(F,T), IsRegularFrame F T t := by
  obtain ⟨W, hy, s, hs⟩ := exists_regularFrame F n hF y
  obtain ⟨T, hT, hyT, i⟩ := exists_isAffineOpen_mem_and_subset hy
  exact ⟨T, hT, hyT, _, regularFrame_restrict F hs (show T ≤ W from i)⟩

theorem holoIncl (j : W ≤ U) : holoOpen f W ≤ holoOpen f U := fun _ hx => j hx

theorem analytic_denominator {T : Y.Opens} (hT : IsAffineOpen T) (d : Γ(Y,T))
    (a : Γ(Y,Y.basicOpen d)) :
    ∃ (m : ℕ) (b : holoRing (holoOpen f T)),
      holomorphicValue f (Y.basicOpen d) a *
        restrictHolo (holoIncl f (Y.basicOpen_le d)) (holomorphicValue f T d) ^ m =
      restrictHolo (holoIncl f (Y.basicOpen_le d)) b := by
  letI := hT.isLocalization_basicOpen d
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj d a
  refine ⟨m, holomorphicValue f T b, ?_⟩
  let j := Y.basicOpen_le d
  change a * (Y.presheaf.map (homOfLE j).op d) ^ m =
    Y.presheaf.map (homOfLE j).op b at hb
  have e := congrArg (holomorphicValue f (Y.basicOpen d)) hb
  rw [map_mul, map_pow, holomorphicValue_res, holomorphicValue_res] at e
  exact e

def IsExpansion (a : formsOver R (⊤ : Opens V)) (s : Fin n → Γ(F,U))
    (c : Fin n → holoRing (holoOpen f U)) : Prop :=
  frameMap ↥(holoRing (holoOpen f U))
    (fun i => restrictedImage f φ (le_refl (holoOpen f U)) (s i)) c =
      cutForms R le_top a

theorem exists_expansion (h : HasComparisonFrames f φ n) (a : formsOver R (⊤ : Opens V))
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s) :
    ∃ c : Fin n → holoRing (holoOpen f U), IsExpansion f φ a s c :=
  (analyticFrame_bijective f φ h s hs (le_refl (holoOpen f U))).2 (cutForms R le_top a)

theorem expansion_restrict (j : W ≤ U) {a : formsOver R (⊤ : Opens V)}
    {s : Fin n → Γ(F,U)} {c : Fin n → holoRing (holoOpen f U)}
    (e : IsExpansion f φ a s c) :
    frameMap ↥(holoRing (holoOpen f W))
      (fun i => restrictedImage f φ (holoIncl f j) (s i))
      (fun i => restrictHolo (holoIncl f j) (c i)) = cutForms R le_top a := by
  unfold IsExpansion at e
  have he := congrArg (cutForms R (holoIncl f j)) e
  exact (cutForms_frameMap R (holoIncl f j)
    (fun i => restrictedImage f φ (le_refl (holoOpen f U)) (s i)) c).symm.trans he

theorem expansion_denominator (h : HasComparisonFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s)
    {T : Y.Opens} (hT : IsAffineOpen T) (t : Fin n → Γ(F,T)) (ht : IsRegularFrame F T t)
    (d : Γ(Y,T)) (j : Y.basicOpen d ≤ U) (i : Fin n) :
    ∃ m : ℕ, ∀ (a : formsOver R (⊤ : Opens V)) (c : Fin n → holoRing (holoOpen f U)),
      IsExpansion f φ a s c → ∃ b : holoRing (holoOpen f T),
        restrictHolo (holoIncl f j) (c i) *
          restrictHolo (holoIncl f (Y.basicOpen_le d)) (holomorphicValue f T d) ^ m =
        restrictHolo (holoIncl f (Y.basicOpen_le d)) b := by
  let Z := Y.basicOpen d
  let k : Z ≤ T := Y.basicOpen_le d
  let D := holoOpen f Z
  let u (l : Fin n) : formsOver R D := restrictedImage f φ (holoIncl f j) (s l)
  let v (l : Fin n) : formsOver R D := restrictedImage f φ (holoIncl f k) (t l)
  choose r hr using fun l => (hs Z j).2 (regularRes F k (t l))
  let g (l w : Fin n) : holoRing D := holomorphicValue f Z (r l w)
  have hg (l : Fin n) : frameMap ↥(holoRing D) u (g l) = v l := by
    let m := le_refl D
    let p (w : Fin n) := regularRes F j (s w)
    have er : frameMap Γ(Y,Z) p (r l) = regularRes F k (t l) := hr l
    have eu : (fun w => restrictedImage f φ m (p w)) = u :=
      funext fun w => restrictedImage_res f φ j m (holoIncl f j) (s w)
    have e := restrictedImage_frameMap f φ m p (r l)
    rw [er, restrictedImage_res f φ k m (holoIncl f k), eu] at e
    exact e.symm
  obtain ⟨m, hm⟩ := clear_coefficient_row (restrictHolo (holoIncl f k))
    (holomorphicValue f T d) (fun l => g l i)
    (fun l => analytic_denominator f hT d (r l i))
  refine ⟨m, ?_⟩
  intro a c hc
  obtain ⟨b, hb⟩ := exists_expansion f φ h a t ht
  have e := (expansion_restrict f φ j hc).trans (expansion_restrict f φ k hb).symm
  have hu : Function.Bijective (frameMap ↥(holoRing D) u) :=
    analyticFrame_bijective f φ h s hs (holoIncl f j)
  have ec := frame_coordinate_change u v hu g hg
    (fun l => restrictHolo (holoIncl f j) (c l))
    (fun l => restrictHolo (holoIncl f k) (b l)) e i
  obtain ⟨z, hz⟩ := hm b
  exact ⟨z, (congrArg (fun w : holoRing D =>
    w * restrictHolo (holoIncl f k) (holomorphicValue f T d) ^ m) ec).trans hz⟩

/-- Scalar pole control at the boundary, expressed without choosing a
divisor or assuming irreducibility. -/
def HasAlgebraicPoles (U : Y.Opens) (z : holoRing (holoOpen f U)) : Prop :=
  ∀ y : Y, ∃ T : Y.Opens, IsAffineOpen T ∧ y ∈ T ∧
    ∀ (d : Γ(Y,T)) (j : Y.basicOpen d ≤ U), ∃ (m : ℕ) (b : holoRing (holoOpen f T)),
      restrictHolo (holoIncl f j) z *
        restrictHolo (holoIncl f (Y.basicOpen_le d)) (holomorphicValue f T d) ^ m =
      restrictHolo (holoIncl f (Y.basicOpen_le d)) b

theorem expansion_has_algebraic_poles
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : HasComparisonFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s)
    {a : formsOver R (⊤ : Opens V)} {c : Fin n → holoRing (holoOpen f U)}
    (hc : IsExpansion f φ a s c) (i : Fin n) : HasAlgebraicPoles f U (c i) := by
  intro y
  obtain ⟨T, hT, hy, t, ht⟩ := affine_regularFrame hF y
  refine ⟨T, hT, hy, ?_⟩
  intro d j
  obtain ⟨m, hm⟩ := expansion_denominator f φ h s hs hT t ht d j i
  exact ⟨m, hm a c hc⟩

end QHD.StacksBridge.Analytification
