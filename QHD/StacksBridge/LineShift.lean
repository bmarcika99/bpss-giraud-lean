import QHD.StacksBridge.AffineLineGenerator
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjGradedRing.Basic

/-! # Multiplying twists on the embedded projective line

The comparison on overlaps uses values in homogeneous localizations.
Affine generators can therefore be chosen independently on the two
opens. The Stacks trivialization also works when either degree is negative.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjTrivialization
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.EmbeddedLine

attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveSpectrum.isPrime
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} (Y : EmbeddedLine ρ f)
    {U V : X.Opens} {n q : ℤ}

theorem push_qc (n : ℤ) : (Y.push n).IsQuasicoherent := by
  letI : IsClosedImmersion Y.j := Y.closed
  letI : (pLineTwist K n).IsQuasicoherent :=
    inferInstanceAs (SheafOfModules.IsQuasicoherent.{u,u,u}
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K 1) n))
  exact Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
    Y.j (pLineTwist K n)

abbrev patch (U : X.Opens) : Opens (ProjectiveSpectrum.top (polyGrading K 1)) :=
  Y.j ⁻¹ᵁ U

abbrev LocalValue (x : ProjectiveSpectrum.top (polyGrading K 1)) :=
  Localization x.asHomogeneousIdeal.toIdeal.primeCompl

def value (n : ℤ) (U : X.Opens) (s : Γ(Y.push n,U)) (x : Y.patch U) : LocalValue x.val :=
  (show moduleSections (polyGrading K 1) (twistGrading (polyGrading K 1) n)
    (Y.patch U) from s).val x

theorem value_ext {s t : Γ(Y.push n,U)}
    (h : ∀ x : Y.patch U, Y.value n U s x = Y.value n U t x) : s = t :=
  Subtype.ext (funext h)

theorem value_res (h : V ≤ U) (t : Γ(Y.push n,U)) (x : Y.patch V) :
    Y.value n V (OpenCech.res (Y.push n) h t) x =
      Y.value n U t ⟨x.val,h x.property⟩ := rfl

theorem value_smul_mul (b : Γ(X,U)) (g : Γ(Y.push q,U)) (z : Γ(Y.push n,U))
    (v : Γ(Y.push (q + n),U)) (x : Y.patch U)
    (e : Y.value (q + n) U v x = Y.value q U g x * Y.value n U z x) :
    Y.value (q + n) U (b • v) x = Y.value q U (b • g) x * Y.value n U z x := by
  let c := (show (ProjectiveSpectrum.Proj.structureSheaf (polyGrading K 1)).obj.obj
      (op (Y.patch U)) from Y.j.app U b)
  change HomogeneousLocalization.val (c.val x) * Y.value (q + n) U v x =
    (HomogeneousLocalization.val (c.val x) * Y.value q U g x) * Y.value n U z x
  rw [e,mul_assoc]

theorem smaller (h : Y.InChart U) (l : V ≤ U) : Y.InChart V := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun _ hx => hg (l hx)⟩

private theorem fraction_add (q n : ℤ) {g : polyGrading K 1 1}
    (h : Y.patch U ≤ ProjectiveSpectrum.basicOpen (polyGrading K 1) g.val)
    (x : Y.patch U) :
    trivializingFun (polyGrading K 1) (q + n) h x =
      trivializingFun (polyGrading K 1) q h x * trivializingFun (polyGrading K 1) n h x := by
  simp only [trivializingFun,Localization.mk_mul]
  apply Localization.mk_eq_mk_iff.mpr
  apply Localization.r_of_eq
  simp only [Submonoid.coe_mul,← pow_add]
  congr 1 <;> omega

private theorem chart_equiv (g : polyGrading K 1 1)
    (h : Y.patch U ≤ ProjectiveSpectrum.basicOpen (polyGrading K 1) g.val) (n : ℤ) :
    ∃ e : Γ(pLine K,Y.patch U) ≃ₗ[Γ(pLine K,Y.patch U)] Γ(pLineTwist K n,Y.patch U),
      ∀ (b : Γ(pLine K,Y.patch U)) (x : Y.patch U),
        Y.value n U (e b) x =
          HomogeneousLocalization.val
            ((show (ProjectiveSpectrum.Proj.structureSheaf (polyGrading K 1)).obj.obj
              (op (Y.patch U)) from b).val x) * trivializingFun (polyGrading K 1) n h x := by
  -- Keep the integer in the fraction fixed when transporting its degree.
  let Q (d : ℤ) := ∃ e : Γ(pLine K,Y.patch U) ≃ₗ[Γ(pLine K,Y.patch U)]
      Γ(pLineTwist K d,Y.patch U),
    ∀ (b : Γ(pLine K,Y.patch U)) (x : Y.patch U), Y.value d U (e b) x =
      HomogeneousLocalization.val
        ((show (ProjectiveSpectrum.Proj.structureSheaf (polyGrading K 1)).obj.obj
          (op (Y.patch U)) from b).val x) * trivializingFun (polyGrading K 1) n h x
  have H : Q (n * ((1 : ℕ) : ℤ)) :=
    ⟨trivializingEquiv (polyGrading K 1) g.property n h,fun _ _ => rfl⟩
  have hn : n * ((1 : ℕ) : ℤ) = n := mul_one n
  exact (congrArg Q hn).mp H

/-- A generator of degree q, together with the effect of multiplication
by that generator on a second twist of arbitrary degree. -/
structure Shift (U : X.Opens) (q n : ℤ) where
  gen : Γ(Y.push q,U)
  cyclic : ∀ s : Γ(Y.push q,U), ∃ b : Γ(X,U), s = b • gen
  unit : ∀ x : Y.patch U, IsUnit (Y.value q U gen x)
  equiv : Γ(Y.push n,U) ≃ₗ[Γ(X,U)] Γ(Y.push (q + n),U)
  product : ∀ (z : Γ(Y.push n,U)) (x : Y.patch U),
    Y.value (q + n) U (equiv z) x = Y.value q U gen x * Y.value n U z x

theorem shift_exists (hu : IsAffineOpen U) (h : Y.InChart U) (q n : ℤ) :
    Nonempty (Y.Shift U q n) := by
  letI : IsClosedImmersion Y.j := Y.closed
  obtain ⟨g,hg⟩ := h
  obtain ⟨l,hl⟩ := Y.chart_equiv (U := U) g hg q
  obtain ⟨a,ha⟩ := Y.chart_equiv (U := U) g hg n
  obtain ⟨b,hb⟩ := Y.chart_equiv (U := U) g hg (q+n)
  let e := a.symm.trans b
  let d : Γ(Y.push n,U) ≃ₗ[Γ(X,U)] Γ(Y.push (q + n),U) :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := fun x y => map_add e x y
      map_smul' := fun r x => by
        let r' : Γ(pLine K,Y.patch U) := Y.j.app U r
        let x' : Γ(pLineTwist K n,Y.patch U) := x
        change e (r' • x') = r' • e x'
        exact map_smul e r' x' }
  have one (x : Y.patch U) : Y.value q U (l 1) x = trivializingFun (polyGrading K 1) q hg x := by
    rw [hl]
    exact (congrArg (fun s : LocalValue x.val =>
      s * trivializingFun (polyGrading K 1) q hg x)
        (HomogeneousLocalization.val_one (𝒜 := polyGrading K 1)
          (x := x.val.asHomogeneousIdeal.toIdeal.primeCompl))).trans
        (one_mul _)
  refine ⟨⟨l 1,?_,?_,d,?_⟩⟩
  · intro s
    obtain ⟨r,hr⟩ := l.surjective s
    obtain ⟨c,hc⟩ := Y.j.app_surjective U hu r
    refine ⟨c,?_⟩
    change (s : Γ(pLineTwist K q,Y.patch U)) = Y.j.app U c • l 1
    rw [hc,← map_smul,smul_eq_mul,mul_one,hr]
  · intro x
    rw [one]
    exact isUnit_trivializingFun (polyGrading K 1) q hg x
  · intro z x
    obtain ⟨r,hr⟩ := a.surjective z
    have e₁ : d z = b r := by
      change b (a.symm z) = b r
      exact congrArg b ((congrArg a.symm hr.symm).trans (a.symm_apply_apply r))
    have e₂ : Y.value n U z x = Y.value n U (a r) x := congrArg
      (fun z : Γ(Y.push n,U) => Y.value n U z x) hr.symm
    rw [e₁,e₂,hb,one,ha,Y.fraction_add (g := g)]
    ring

end QHD.StacksBridge.EmbeddedLine

#print axioms QHD.StacksBridge.EmbeddedLine.push_qc
#print axioms QHD.StacksBridge.EmbeddedLine.shift_exists
