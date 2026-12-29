import QHD.StacksBridge.LineDegree

/-! # The restriction of one component equation to another

The class of a local equation of Eⱼ generates O(−Eⱼ) on Eᵢ. Dualize
this generator on both affines. Its transition is the inverse of
the change of equation and has exponent Eᵢ · Eⱼ for distinct indices.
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

variable {i j : ι} {L : EmbeddedLine ρ f} {m : ℤ}

namespace Restriction

variable (a : onComponent E (structureModule X) (basisCycle j) i ≅ L.push (-m))
    (e : ComponentEquation E j U)

def sectionOf : Γ(L.push (-m),U.val) :=
  sectionsIso a U.val ((branchπ E (structureModule X) (basisCycle j) i).app U.val e.lift)

theorem generates [(structureModule X).IsCoherent] (s : Γ(L.push (-m),U.val)) :
    ∃ b : Γ(X,U.val), s = b • sectionOf a e := by
  obtain ⟨r, hr⟩ := (sectionsIso a U.val).surjective s
  let F := twisted E (structureModule X) (basisCycle j)
  let I := integralCycleIdeal E (basisCycle i)
  letI : F.IsQuasicoherent := twisted_qc E (structureModule X) (basisCycle j)
  letI : (cycleTwist I F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 F
  have he := ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (cycleTwistι I F)
  have onto : Function.Surjective ((branchπ E (structureModule X) (basisCycle j) i).app U.val) :=
    lift_affine he U.property
  obtain ⟨t, ht⟩ := onto r
  obtain ⟨b, hb⟩ := e.lift_generates t
  exact ⟨b, by rw [← hr, ← ht, hb, Scheme.Modules.Hom.app_smul, map_smul] <;> rfl⟩

theorem shrink (h : W.val ≤ U.val) :
    sectionOf a (e.restrictTo (V := W) h) = res (L.push (-m)) h (sectionOf a e) := by
  have he : (e.restrictTo (V := W) h).lift =
      res (twisted E (structureModule X) (basisCycle j)) h e.lift := by
    apply inj_app (ComponentEquation.inclusion E j) W.val
    rw [app_res, (e.restrictTo (V := W) h).lift_apply, e.lift_apply] <;> rfl
  unfold sectionOf
  rw [he, app_res, sectionsIso_res]

theorem scale {e' : ComponentEquation E j U} {b : Γ(X,U.val)} (hb : e'.x = b * e.x) :
    sectionOf a e' = b • sectionOf a e := by
  have he : e'.lift = b • e.lift := by
    apply inj_app (ComponentEquation.inclusion E j) U.val
    rw [e'.lift_apply, Scheme.Modules.Hom.app_smul, e.lift_apply]
    exact hb
  unfold sectionOf
  rw [he, Scheme.Modules.Hom.app_smul, map_smul]

variable {a e}

theorem dual_change {e' : ComponentEquation E j U} {b : Γ(X,U.val)}
    {z w : Γ(L.push m,U.val)}
    (hz : L.Dual (sectionOf a e) z) (hw : L.Dual (sectionOf a e') w)
    (hb : e'.x = b * e.x) : z = b • w := by
  rw [scale a e hb] at hw
  exact hz.unique hw.change

end Restriction

open LaurentPolynomial Restriction

private theorem turn {p q : Polynomial K} {c : K} (hc : c ≠ 0)
    (h : p.toLaurent = C c * T m * invert q.toLaurent) : AtInfinity m q := by
  apply laurent_glue (q := p) (c := c⁻¹)
  have e : invert p.toLaurent = C c * T (-m) * q.toLaurent := by
    rw [h, map_mul, map_mul, invert_C, invert_T, involutive_invert _]
  rw [e, ← mul_assoc, mul_mul_mul_comm (C (c⁻¹)) (T m) (C c) (T (-m)),
    ← map_mul, inv_mul_cancel₀ hc, map_one, ← T_add, add_neg_cancel, T_zero, one_mul, one_mul]

variable [IsProper f] [(structureModule X).IsCoherent]

theorem on_both_charts (D : TangentCharts Y E M V) (i j : ι) (ne : i ≠ j) :
    AtInfinity (M.entry i j) ((Y i).readOn V.U (D.opens.coordinates i).left (D.onU j).x) ∧
    AtInfinity (M.entry i j) ((Y i).readOn V.V (D.opens.coordinates i).right (D.onV j).x) := by
  let b := D.opens.coordinates i
  let u := D.onU j
  let v := D.onV j
  let u' := u.restrictTo (V := commonOpen f V) V.l
  let v' := v.restrictTo (V := commonOpen f V) V.r
  obtain ⟨a⟩ := D.divisors.single i j
  obtain ⟨z, dz, gz⟩ := (Y i).dual_exists V.affineU (D.opens.in_left i) (M.entry i j)
    (sectionOf a u) (generates a u)
  obtain ⟨w, dw, gw⟩ := (Y i).dual_exists V.affineV (D.opens.in_right i) (M.entry i j)
    (sectionOf a v) (generates a v)
  let F := (Y i).push (M.entry i j)
  have dl : (Y i).Dual (sectionOf a u') (res F V.l z) := by
    unfold u'
    rw [shrink]
    exact dz.restrict V.l
  have dr : (Y i).Dual (sectionOf a v') (res F V.r w) := by
    unfold v'
    rw [shrink]
    exact dw.restrict V.r
  obtain ⟨r, hr⟩ := v'.multiple u'
  obtain ⟨s, hs⟩ := u'.multiple v'
  have er : res F V.r w = r • res F V.l z := dual_change dr dl hr
  have es : res F V.l z = s • res F V.r w := dual_change dl dr hs
  let φ := (Y i).readOn V.over b.both
  have unit : φ r * φ s = 1 := by
    have hz : (r*s-1) • res F V.l z = 0 := by
      rw [sub_smul, one_smul, mul_comm r s, mul_smul, ← er, ← es, sub_self]
    have he := (dl.annihilator _).mp hz
    have h : φ (r*s-1) = 0 := by
      let e : Γ(pLine K, (Y i).j ⁻¹ᵁ (commonOpen f V).val) ≃+* LaurentPolynomial K :=
        b.both
      change e ((Y i).j.app (commonOpen f V).val (r*s-1)) = 0
      exact (congrArg (fun t : Γ(pLine K, (Y i).j ⁻¹ᵁ (commonOpen f V).val) =>
        e t) he).trans (map_zero e)
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at h
  obtain ⟨c, n, hc, he⟩ := AffineAxis.laurent_unit unit
  have hn := transition_degree V (Y i) (M.offdiag i j ne) b z w gz gw
    (fun x => dz.annihilator x) (fun x => dw.annihilator x) (fun x => dl.annihilator x)
    r er hc he
  subst n
  have glue : ((Y i).readOn V.U b.left u.x).toLaurent =
      C c * T (M.entry i j) * invert ((Y i).readOn V.V b.right v.x).toLaurent := by
    have e : φ u'.x = φ r * φ v'.x := by rw [hr, map_mul]
    rw [he] at e
    exact ((Y i).read_left (U := V.U) (V := V.V) b u.x).symm.trans
      (e.trans (congrArg (fun t => C c * T (M.entry i j) * t)
        ((Y i).read_right (U := V.U) (V := V.V) b v.x)))
  exact ⟨laurent_glue glue, turn hc glue⟩

end QHD.StacksBridge.OpenCech.Crossings

#print axioms QHD.StacksBridge.OpenCech.Crossings.Restriction.generates
#print axioms QHD.StacksBridge.OpenCech.Crossings.Restriction.dual_change
#print axioms QHD.StacksBridge.OpenCech.Crossings.on_both_charts
