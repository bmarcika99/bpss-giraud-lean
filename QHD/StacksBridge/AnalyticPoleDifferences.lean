import QHD.StacksBridge.AnalyticBundleFrames

/-! # Pole control for holomorphic sections modulo regular sections

In a frame on U, a holomorphic section can have an essential singularity
at the boundary of U. Suppose that near every boundary point it agrees
with another holomorphic section up to a regular section on the overlap.
The transition matrix and the additive correction each have a denominator
on a principal open. Clearing both makes the coefficients algebraic.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

theorem clear_sum_denominators {A B : Type} [CommRing A] [CommRing B]
    (ρ : A →+* B) (d : A) (x y : B)
    (hx : ∃ (m : ℕ) (u : A), x * (ρ d) ^ m = ρ u)
    (hy : ∃ (l : ℕ) (v : A), y * (ρ d) ^ l = ρ v) :
    ∃ (k : ℕ) (w : A), (x + y) * (ρ d) ^ k = ρ w := by
  obtain ⟨m, u, hu⟩ := hx
  obtain ⟨l, v, hv⟩ := hy
  refine ⟨m + l, u * d ^ l + v * d ^ m, ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hu, ← hv, add_mul, pow_add]
  ring

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {M : _root_.Modules (holoSpace V)}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directBundle f M)
  {U W T : Y.Opens} {n : ℕ}

def InFrame (s : Fin n → Γ(F,U)) (a : Γ(directBundle f M,U))
    (c : Fin n → holoRing (holoOpen f U)) : Prop :=
  frameMap ↥(holoRing (holoOpen f U)) (fun i => bundleImage f φ U (s i)) c =
    (show bundleSections f M U from a)

theorem InFrame.restrict {s : Fin n → Γ(F,U)} {a : Γ(directBundle f M,U)}
    {c : Fin n → holoRing (holoOpen f U)} (h : InFrame f φ s a c) (j : W ≤ U) :
    InFrame f φ (fun i => regularRes F j (s i)) (OpenCech.res (directBundle f M) j a)
      (fun i => restrictHolo (holoIncl f j) (c i)) := by
  unfold InFrame at h ⊢
  have he := congrArg (bundleCut f M j) h
  rw [image_frameMap] at he
  have hu : (fun i => bundleCut f M j (bundleImage f φ U (s i))) =
      fun i => bundleImage f φ W (regularRes F j (s i)) :=
    funext fun i => bundleCut_image f φ j (s i)
  rw [hu] at he
  exact he

/-- Change of frame with an additive correction defined over the scheme. -/
theorem affine_change_with_difference
    (h : BundleFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s) (t : Fin n → Γ(F,T))
    (j : W ≤ U) (k : W ≤ T)
    {a : Γ(directBundle f M,U)} {b : Γ(directBundle f M,T)}
    {c : Fin n → holoRing (holoOpen f U)} {e : Fin n → holoRing (holoOpen f T)}
    (ha : InFrame f φ s a c) (hb : InFrame f φ t b e)
    (z : Γ(F,W)) (hz : φ.app W z =
      OpenCech.res (directBundle f M) j a - OpenCech.res (directBundle f M) k b) (i : Fin n) :
    ∃ (g : Fin n → Γ(Y,W)) (r : Γ(Y,W)),
      restrictHolo (holoIncl f j) (c i) =
        (∑ l, restrictHolo (holoIncl f k) (e l) * holomorphicValue f W (g l)) +
          holomorphicValue f W r := by
  let D := holoOpen f W
  let p (l : Fin n) := regularRes F j (s l)
  let u (l : Fin n) := bundleImage f φ W (p l)
  let v (l : Fin n) := bundleImage f φ W (regularRes F k (t l))
  choose g hg using fun l => (hs W j).2 (regularRes F k (t l))
  have ev (l : Fin n) :
      frameMap ↥(holoRing D) u (fun w => holomorphicValue f W (g l w)) = v l := by
    have hgl : frameMap Γ(Y,W) p (g l) = regularRes F k (t l) := hg l
    have he := image_frameMap (bundleImage f φ W) p (g l)
    rw [hgl] at he
    exact he.symm
  obtain ⟨r, hr⟩ := (hs W j).2 z
  have hr' : frameMap Γ(Y,W) p r = z := hr
  have he := image_frameMap (bundleImage f φ W) p r
  rw [hr'] at he
  let x (l : Fin n) := restrictHolo (holoIncl f j) (c l)
  let y (l : Fin n) := restrictHolo (holoIncl f k) (e l)
  let w (l : Fin n) := holomorphicValue f W (r l)
  have ed : frameMap ↥(holoRing D) u w =
      frameMap ↥(holoRing D) u x - frameMap ↥(holoRing D) v y := by
    refine he.symm.trans ?_
    have ea : frameMap ↥(holoRing D) u x =
        (show bundleSections f M W from OpenCech.res (directBundle f M) j a) :=
      InFrame.restrict f φ ha j
    have eb : frameMap ↥(holoRing D) v y =
        (show bundleSections f M W from OpenCech.res (directBundle f M) k b) :=
      InFrame.restrict f φ hb k
    rw [ea, eb]
    exact hz
  have eq : frameMap ↥(holoRing D) u (x - w) = frameMap ↥(holoRing D) v y := by
    rw [map_sub, ed, sub_sub_cancel]
  have hu : Function.Bijective (frameMap ↥(holoRing D) u) :=
    h W p (regularFrame_restrict F hs j)
  have hc := frame_coordinate_change u v hu (fun l w => holomorphicValue f W (g l w))
    ev (x - w) y eq i
  exact ⟨fun l => g l i, r i, sub_eq_iff_eq_add.mp (show x i - w i = _ from hc)⟩

/-- An affine lift modulo the regular subsheaf is itself regular. The
local lifts can depend on the neighbourhood and the correction on d. -/
theorem regular_of_local_differences
    (h : BundleFrames f φ n) (hp : AlgebraizesPoles f)
    (hU : IsAffineOpen U) (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s)
    (a : Γ(directBundle f M,U))
    (localData : ∀ y : Y, ∃ T : Y.Opens, IsAffineOpen T ∧ y ∈ T ∧
      ∃ (t : Fin n → Γ(F,T)) (b : Γ(directBundle f M,T)), IsRegularFrame F T t ∧
        ∀ (d : Γ(Y,T)) (j : Y.basicOpen d ≤ U), ∃ z : Γ(F,Y.basicOpen d),
          φ.app (Y.basicOpen d) z = OpenCech.res (directBundle f M) j a -
            OpenCech.res (directBundle f M) (Y.basicOpen_le d) b) :
    ∃ z : Γ(F,U), φ.app U z = a := by
  obtain ⟨c, hc⟩ := (h U s hs).2 (show bundleSections f M U from a)
  have poles (i : Fin n) : HasAlgebraicPoles f U (c i) := by
    intro y
    obtain ⟨T, hT, hy, t, b, ht, hdiff⟩ := localData y
    obtain ⟨e, he⟩ := (h T t ht).2 (show bundleSections f M T from b)
    refine ⟨T, hT, hy, ?_⟩
    intro d j
    obtain ⟨z, hz⟩ := hdiff d j
    obtain ⟨g, r, hr⟩ := affine_change_with_difference f φ h s hs t j (Y.basicOpen_le d)
      (a := a) (b := b) (c := c) (e := e) hc he z hz i
    rw [hr]
    refine clear_sum_denominators (restrictHolo (holoIncl f (Y.basicOpen_le d)))
      (holomorphicValue f T d) _ _ ?_ (analytic_denominator f hT d r)
    obtain ⟨m, hm⟩ := clear_coefficient_row (restrictHolo (holoIncl f (Y.basicOpen_le d)))
      (holomorphicValue f T d) (fun l => holomorphicValue f (Y.basicOpen d) (g l))
      (fun l => analytic_denominator f hT d (g l))
    exact ⟨m, hm e⟩
  choose r hr using fun i => hp U hU (c i) (poles i)
  refine ⟨frameMap Γ(Y,U) s r, ?_⟩
  have er : (fun i => holomorphicValue f U (r i)) = c := funext hr
  have he := image_frameMap (bundleImage f φ U) s r
  rw [er] at he
  exact he.trans hc

/-- The same argument applies to the auxiliary bundles that occur
as middle terms and quotients in short exact sequences. -/
theorem bundle_global_bijective
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : BundleFrames f φ n)
    (hf : ∀ U : Y.Opens, Function.Injective (holomorphicValue f U))
    (hp : AlgebraizesPoles f) : Function.Bijective (φ.app ⊤) := by
  have hi := bundle_injective f φ hF h hf
  refine ⟨hi ⊤, fun a => lift_global_of_local φ hi a ?_⟩
  intro x
  obtain ⟨U, hU, hx, s, hs⟩ := affine_regularFrame hF x
  refine ⟨U, hx, regular_of_local_differences f φ h hp hU s hs _ ?_⟩
  intro y
  obtain ⟨T, hT, hy, t, ht⟩ := affine_regularFrame hF y
  refine ⟨T, hT, hy, t, OpenCech.res (directBundle f M) le_top a, ht, ?_⟩
  intro d j
  refine ⟨0, ?_⟩
  rw [OpenCech.res_res, OpenCech.res_res, sub_self]
  exact map_zero (φ.app (Y.basicOpen d)).hom

end QHD.StacksBridge.Analytification
