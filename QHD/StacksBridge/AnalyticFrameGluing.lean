import QHD.StacksBridge.AnalyticFrameTransfer

/-! # Global coordinates over a regular trivialization

On overlaps the two coefficient tuples agree by uniqueness in the
smaller analytic frame. Gluing those coefficients gives a comparison
isomorphism over every analytic open above the trivialization.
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

section Gluing

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : FormLaw E)
  {D B : Opens V} {n : ℕ}

def cutForms (j : B ≤ D) : ↥(formsOver R D) →ₛₗ[restrictHolo j] ↥(formsOver R B) where
  toFun a := restrictForm R j a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of a frame expansion, with the two holomorphic scalar rings fixed. -/
theorem cutForms_frameMap (j : B ≤ D) (u : Fin n → formsOver R D)
    (c : Fin n → holoRing D) :
    cutForms R j (frameMap ↥(holoRing D) u c) =
      frameMap ↥(holoRing B) (fun i => cutForms R j (u i))
        (fun i => restrictHolo j (c i)) :=
  image_frameMap (A := ↥(holoRing D)) (B := ↥(holoRing B))
    (M := ↥(formsOver R D)) (N := ↥(formsOver R B)) (ρ := restrictHolo j)
    (cutForms R j) u c

theorem holomorphicFrame_glue (u : Fin n → formsOver R D)
    (h : ∀ x : D, ∃ U : Opens V, x.val ∈ U ∧ ∃ k : U ≤ D,
      ∀ (W : Opens V) (j : W ≤ U),
        Function.Bijective (frameMap ↥(holoRing W)
          (fun i => cutForms R (j.trans k) (u i)))) :
    Function.Bijective (frameMap ↥(holoRing D) u) := by
  classical
  choose U hx k hu using h
  have on_open (x : D) :
      Function.Bijective (frameMap ↥(holoRing (U x)) (fun i => cutForms R (k x) (u i))) :=
    hu x _ le_rfl
  constructor
  · intro a b e
    funext i
    apply Subtype.ext
    funext x
    have d := (cutForms_frameMap R (k x) u a).symm.trans
      ((congrArg (cutForms R (k x)) e).trans (cutForms_frameMap R (k x) u b))
    exact congrArg (fun z : holoRing (U x) => z.val ⟨x.val, hx x⟩)
      (congrFun ((on_open x).1 d) i)
  · intro t
    choose c hc using fun x : D => (on_open x).2 (cutForms R (k x) t)
    have agree (x y : D) :
        (fun i => restrictHolo (inf_le_left : U x ⊓ U y ≤ U x) (c x i)) =
          fun i => restrictHolo (inf_le_right : U x ⊓ U y ≤ U y) (c y i) := by
      have a : U x ⊓ U y ≤ U x := inf_le_left
      have b : U x ⊓ U y ≤ U y := inf_le_right
      have ex := (cutForms_frameMap R a (fun i => cutForms R (k x) (u i)) (c x)).symm.trans
        (congrArg (cutForms R a) (hc x))
      have ey := (cutForms_frameMap R b (fun i => cutForms R (k y) (u i)) (c y)).symm.trans
        (congrArg (cutForms R b) (hc y))
      apply (hu x _ a).1
      exact ex.trans ey.symm
    have glue (i : Fin n) : ∃ z : holoRing D, ∀ x : D, restrictHolo (k x) z = c x i := by
      obtain ⟨z, hz, _⟩ := form_glue functionLaw U (fun x => c x i)
        (fun x y => congrFun (agree x y) i)
      have j : D ≤ iSup U := fun x hxd => Opens.mem_iSup.mpr ⟨⟨x, hxd⟩, hx ⟨x, hxd⟩⟩
      exact ⟨restrictHolo j z, fun x => hz x⟩
    choose a ha using glue
    refine ⟨a, ?_⟩
    apply Subtype.ext
    funext x
    have e := cutForms_frameMap R (k x) u a
    have ec : (fun i => restrictHolo (k x) (a i)) = c x := funext fun i => ha i x
    rw [ec] at e
    exact congrArg (fun w : formsOver R (U x) => w.val ⟨x.val, hx x⟩) (e.trans (hc x))

end Gluing

section TensorCriterion

variable {A B M N : Type} [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {ρ : A →+* B} {n : ℕ}

/-- Bijectivity of the canonical extension of a semilinear section map.
The structure keeps the tensor-product expression out of definitional equality
checking at concrete sheaves of sections. Its sole field is the original
bijectivity condition. -/
structure SectionExtensionBijective (g : M →ₛₗ[ρ] N) : Prop where
  bijective : letI : Algebra A B := ρ.toAlgebra
    Function.Bijective (extendSections g)

theorem sectionExtensionBijective_iff (g : M →ₛₗ[ρ] N) :
    SectionExtensionBijective g ↔ (letI : Algebra A B := ρ.toAlgebra
      Function.Bijective (extendSections g)) :=
  ⟨fun h => h.bijective, fun h => ⟨h⟩⟩

theorem sectionExtensionBijective_of_frames (g : M →ₛₗ[ρ] N) (s : Fin n → M)
    (hs : Function.Bijective (frameMap A s))
    (ht : Function.Bijective (frameMap B (fun i => g (s i)))) :
    SectionExtensionBijective g :=
  ⟨extendSections_bijective g s hs ht⟩

end TensorCriterion

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {R : FormLaw E}
  (f : holoSpace V ⟶ Y.toRingedSpace) {F : Y.Modules} (φ : F ⟶ directForms f R)
  {U W : Y.Opens} {D : Opens V} {n : ℕ}

/-- The semilinear comparison map on frame expansions, with all scalar rings
and module carriers fixed before elaborating the generic frame lemma. -/
theorem restrictedImage_frameMap (k : D ≤ holoOpen f U) (s : Fin n → Γ(F,U))
    (c : Fin n → Γ(Y,U)) :
    restrictedImage f φ k (frameMap Γ(Y,U) s c) =
      frameMap ↥(holoRing D) (fun i => restrictedImage f φ k (s i))
        (fun i => analyticScalars f k (c i)) :=
  image_frameMap (A := Γ(Y,U)) (B := ↥(holoRing D))
    (M := Γ(F,U)) (N := ↥(formsOver R D)) (ρ := analyticScalars f k)
    (restrictedImage f φ k) s c

theorem analyticFrame_bijective (h : HasComparisonFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s) (k : D ≤ holoOpen f U) :
    Function.Bijective (frameMap ↥(holoRing D) (fun i => restrictedImage f φ k (s i))) := by
  apply holomorphicFrame_glue R
  intro x
  obtain ⟨A, hx, l, ha⟩ := analyticFrame_near f φ h s hs x.val (k x.property)
  refine ⟨A ⊓ D, ⟨hx, x.property⟩, inf_le_right, ?_⟩
  intro B j
  exact ha B (j.trans inf_le_left)

/-- The map on the tensor product is canonical. A choice of basis is
used only to prove bijectivity. -/
theorem analyticTensor_bijective (h : HasComparisonFrames f φ n)
    (s : Fin n → Γ(F,U)) (hs : IsRegularFrame F U s) (k : D ≤ holoOpen f U) :
    SectionExtensionBijective (A := Γ(Y,U)) (B := ↥(holoRing D))
      (M := Γ(F,U)) (N := ↥(formsOver R D)) (ρ := analyticScalars f k)
      (restrictedImage f φ k) := by
  -- Infer the ring/module dictionaries and the semilinear map from the
  -- goal, rather than synthesizing them again in a separate application.
  refine @sectionExtensionBijective_of_frames _ _ _ _ _ _ _ _ _ _ _ _ _ s ?_ ?_
  · exact regularFrame_bijective F hs
  · exact analyticFrame_bijective f φ h s hs k

end QHD.StacksBridge.Analytification
