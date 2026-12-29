import QHD.StacksBridge.ExceptionalCenters

/-! # Measuring the transition of a line of nonnegative degree

Given local cyclic generators of a pushed-forward line, read coefficients
in the two standard polynomial rings. Count the sections that glue using
their actual Laurent transition and compare with projective-line cohomology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.Crossings
open QHD.Numerical QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F : X.Modules}

open LaurentPolynomial

/-- Coefficients in a cyclic generator, with the scalar action induced from the base. -/
theorem polynomial_coefficients (L : EmbeddedLine ρ f) (U : X.affineOpens)
    (e : Γ(pLine K,L.j ⁻¹ᵁ U.val) ≃+* Polynomial K)
    (ec : ∀ c, e (LineCoordinates.scalar K (L.j ⁻¹ᵁ U.val) c) = Polynomial.C c)
    (z : Γ(F,U.val)) (gen : ∀ s : Γ(F,U.val), ∃ b : Γ(X,U.val), s = b • z)
    (ann : ∀ b : Γ(X,U.val), b • z = 0 ↔ L.j.app U.val b = 0) :
    ∃ m : fieldSections ρ f F U.val →ₗ[K] Polynomial K,
      Function.Bijective m ∧ ∀ b : Γ(X,U.val), m (b • z) = L.readOn U.val e b := by
  let φ := L.readOn U.val e
  have eq (a b : Γ(X,U.val)) : a • z = b • z ↔ φ a = φ b := by
    rw [← sub_eq_zero, ← sub_smul, ann, map_sub, sub_eq_zero]
    exact ⟨fun h => congrArg e h, fun h => e.injective h⟩
  choose r hr using gen
  have read (b : Γ(X,U.val)) : φ (r (b • z)) = φ b := (eq _ _).mp (hr _).symm
  let m : fieldSections ρ f F U.val →ₗ[K] Polynomial K := {
    toFun s := φ (r s)
    map_add' s t := by
      change φ (r (s + t)) = φ (r s) + φ (r t)
      refine Eq.trans ?_ (map_add φ (r s) (r t))
      apply (eq _ _).mp
      rw [add_smul, ← hr (s+t), ← hr s, ← hr t] <;> rfl
    map_smul' c s := by
      let k := scalars X U.val (baseRingHom A f (ρ c))
      let t : Γ(F,U.val) := s
      have hk : φ k = Polynomial.C c := by
        change e (L.j.app U.val (scalars X U.val (baseRingHom A f (ρ c)))) = _
        rw [L.pull_scalar, ec]
      change φ (r (k • t)) = c • φ (r t)
      calc
        _ = φ (k * r t) := (eq _ _).mp (by rw [mul_smul, ← hr (k • t), ← hr t])
        _ = c • φ (r t) := by rw [map_mul, hk, Algebra.smul_def] <;> rfl }
  refine ⟨m, ⟨?_, ?_⟩, read⟩
  · intro s t h
    exact (hr s).trans (((eq (r s) (r t)).mpr h).trans (hr t).symm)
  · intro p
    obtain ⟨b, hb⟩ := L.readOn_onto U e p
    exact ⟨b • z, (read b).trans hb⟩

private theorem dimension (V : Cover X)
    [FiniteDimensional K (fieldH ρ f 0 F)]
    (l : fieldSections ρ f F V.U →ₗ[K] Polynomial K)
    (r : fieldSections ρ f F V.V →ₗ[K] Polynomial K)
    (hl : Function.Bijective l) (hr : Function.Bijective r)
    {c : K} (hc : c ≠ 0) (n : ℤ)
    (matchOn : ∀ s t, restrict ρ f F V.l s = restrict ρ f F V.r t ↔
      (l s).toLaurent = C c * T n * invert (r t).toLaurent) :
    (Module.finrank K (fieldH ρ f 0 F) : ℤ) = max 0 (n+1) := by
  let m := l.comp (atOpen ρ f F V.U)
  have glue (s : fieldH ρ f 0 F) :
      (m s).toLaurent = C c * T n * invert (r (atOpen ρ f F V.V s)).toLaurent :=
    (matchOn (atOpen ρ f F V.U s) (atOpen ρ f F V.V s)).mp
      (by rw [atOpen_res, atOpen_res])
  have nz : C c * T n ≠ (0 : LaurentPolynomial K) :=
    (((isUnit_iff_ne_zero.mpr hc).map (C : K →+* LaurentPolynomial K)).mul (isUnit_T n)).ne_zero
  refine coefficient_count m ?_ n (fun s => laurent_glue (glue s)) ?_
  · intro s t h
    apply V.joint
    · exact hl.1 h
    · apply hr.1
      apply Polynomial.toLaurent_injective
      apply (invert (R := K)).injective
      apply mul_left_cancel₀ nz
      rw [← glue s, ← glue t, h]
  · intro k hk
    obtain ⟨q, hq⟩ := laurent_monomial hc k hk
    obtain ⟨s, hs⟩ := hl.2 (Polynomial.X ^ k)
    obtain ⟨t, ht⟩ := hr.2 q
    obtain ⟨x, hx, _⟩ := V.descend (ρ := ρ) (f := f) (F := F) s t
      ((matchOn s t).mpr (by rw [hs, ht, hq]))
    exact ⟨x, (congrArg l hx).trans hs⟩

theorem transition_degree (V : Cover X) (L : EmbeddedLine ρ f) {m : ℤ} (hm : 0 ≤ m)
    (b : LineCoordinates.Pair K (L.j ⁻¹ᵁ V.U) (L.j ⁻¹ᵁ V.V))
    (z : Γ(L.push m,V.U)) (w : Γ(L.push m,V.V))
    (gz : ∀ s : Γ(L.push m,V.U), ∃ a : Γ(X,V.U), s = a • z)
    (gw : ∀ s : Γ(L.push m,V.V), ∃ a : Γ(X,V.V), s = a • w)
    (az : ∀ a : Γ(X,V.U), a • z = 0 ↔ L.j.app V.U a = 0)
    (aw : ∀ a : Γ(X,V.V), a • w = 0 ↔ L.j.app V.V a = 0)
    (ab : ∀ a : Γ(X,V.over), a • res (L.push m) V.l z = 0 ↔ L.j.app V.over a = 0)
    (u : Γ(X,V.over)) (hu : res (L.push m) V.r w = u • res (L.push m) V.l z)
    {c : K} (hc : c ≠ 0) {n : ℤ} (he : L.readOn V.over b.both u = C c * T n) :
    n = m := by
  let F := L.push m
  obtain ⟨l, hl, el⟩ := polynomial_coefficients (F := F) L (firstOpen V) b.left b.left_C z gz az
  obtain ⟨r, hr, er⟩ := polynomial_coefficients (F := F) L (secondOpen V) b.right b.right_C w gw aw
  let e := (L.cohomology m 0).toLinearEquiv
  letI : FiniteDimensional K (fieldH ρ f 0 F) :=
    ((p1H0Basis K m).map e.symm).finiteDimensional_of_finite
  have eq (a d : Γ(X,V.over)) :
      a • res F V.l z = d • res F V.l z ↔ L.readOn V.over b.both a = L.readOn V.over b.both d := by
    rw [← sub_eq_zero, ← sub_smul, ab, map_sub, sub_eq_zero]
    exact ⟨fun h => congrArg b.both h, fun h => b.both.injective h⟩
  have hd : (Module.finrank K (fieldH ρ f 0 F) : ℤ) = max 0 (n+1) := by
    refine dimension (ρ := ρ) (f := f) (F := F) V l r hl hr hc n ?_
    intro s t
    obtain ⟨a, ha⟩ := gz s
    obtain ⟨d, hd⟩ := gw t
    change s = a • z at ha
    change t = d • w at hd
    rw [ha, hd, el, er]
    change res F V.l (a • z) = res F V.r (d • w) ↔ _
    have rs {P : X.Opens} (h : V.over ≤ P) (k : Γ(X,P)) (y : Γ(F,P)) :
        res F h (k • y) = X.presheaf.map (homOfLE h).op k • res F h y :=
      F.map_smul (homOfLE h) k y
    rw [rs V.l a z, rs V.r d w, hu, smul_smul, eq, map_mul, he,
      L.read_left (U := V.U) (V := V.V) b a, L.read_right (U := V.U) (V := V.V) b d,
      mul_comm _ (C c * T n)]
  have heq : Module.finrank K (fieldH ρ f 0 F) = Module.finrank K (P1Coh K m 0) :=
    e.finrank_eq
  rw [heq, p1_h0_finrank] at hd
  omega

end QHD.StacksBridge.OpenCech.Crossings

#print axioms QHD.StacksBridge.OpenCech.Crossings.polynomial_coefficients
#print axioms QHD.StacksBridge.OpenCech.Crossings.transition_degree
