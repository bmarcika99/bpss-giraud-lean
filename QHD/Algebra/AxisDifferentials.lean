import Mathlib
import QHD.Log.AffineAxis

/-! # Differentials along a principal affine line

Writing a = p(a) + s u(a) with p the projection onto K[t] gives
successive coefficients in the normal parameter s. Differentiating
these finite expansions supplies two tests modulo every power of s.
Krull intersection proves independence. Only generation near the line
uses finite generation of the differential module.
-/

noncomputable section

namespace QHD.Log.AffineAxis
open Polynomial

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R] {s : R}

/-- Truncate differentiation after n applications of the remainder map. -/
def jet (s d : R) (u δ : R →ₗ[K] R) : ℕ → R →ₗ[K] R
  | 0 => δ
  | n+1 => δ + d • u + s • ((jet s d u δ n).comp u)

theorem jet_rule [IsLeftCancelMulZero R] (p : R →ₐ[K] R) (u δ : R →ₗ[K] R)
    (hs : s ≠ 0) (hp : ∀ a, p (p a) = p a)
    (hu : ∀ a, s * u a = a - p a) (hδ : ∀ a, δ (p a) = δ a)
    (hm : ∀ a b, δ (a*b) = p a * δ b + p b * δ a)
    (d : R) (n : ℕ) (a b : R) :
    s ^ n ∣ jet s d u δ n (a*b) -
      (a * jet s d u δ n b + b * jet s d u δ n a) := by
  let J := jet s d u δ
  have step (k : ℕ) (x : R) : J (k+1) x = δ x + d * u x + s * J k (u x) := rfl
  have fixed (k : ℕ) (x : R) : J k (p x) = δ x := by
    have h : u (p x) = 0 := mul_left_cancel₀ hs (by rw [hu,hp,sub_self,mul_zero])
    cases k with
    | zero => exact hδ x
    | succ k => rw [step,h,hδ,map_zero,mul_zero,mul_zero,add_zero,add_zero]
  have um (x y : R) : u (x*y) = p x * u y + y * u x := by
    apply mul_left_cancel₀ hs
    rw [hu,map_mul,mul_add,mul_left_comm s (p x),mul_left_comm s y,hu,hu] <;> ring
  have stable (k : ℕ) (x : R) : s ^ k ∣ J (k+1) x - J k x := by
    induction k generalizing x with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      obtain ⟨z,hz⟩ := ih (u x)
      refine ⟨z,?_⟩
      rw [step (k+1) x,step k x,pow_succ]
      linear_combination s * hz
  change s ^ n ∣ J n (a*b) - (a * J n b + b * J n a)
  induction n generalizing a b with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (p a) (u b)
    obtain ⟨r,hr⟩ := ih b (u a)
    obtain ⟨z,hz⟩ := stable n b
    refine ⟨q + r - u a * z,?_⟩
    calc
      _ = s * (J n (p a * u b) - (p a * J n (u b) + u b * J n (p a))) +
          s * (J n (b * u a) - (b * J n (u a) + u a * J n b)) -
          s * u a * (J (n+1) b - J n b) := by
        rw [step n (a*b),step n b,step n a,hm,um,map_add (J n),fixed]
        linear_combination δ a * hu b + (δ b + d * u b + s * J n (u b)) * hu a
      _ = s ^ (n+1) * (q + r - u a * z) := by rw [hq,hr,hz,pow_succ]; ring

/-- Test a relation in the universal module using a derivation into a quotient. -/
theorem test_relation {a b t : R} (h : a • KaehlerDifferential.D K R s +
    b • KaehlerDifferential.D K R t = 0) (I : Ideal R) (J : R →ₗ[K] R)
    (h1 : J 1 = 0) (hm : ∀ x y, J (x*y) - (x * J y + y * J x) ∈ I) :
    a * J s + b * J t ∈ I := by
  let π := Ideal.Quotient.mkₐ K I
  let D : Derivation K R (R ⧸ I) :=
    { toLinearMap := π.toLinearMap.comp J
      map_one_eq_zero' := by change π (J 1) = 0; rw [h1,map_zero]
      leibniz' := by
        intro x y
        have h0 : π (J (x*y) - (x * J y + y * J x)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (hm x y)
        simp only [map_sub π, map_add π, map_mul π, sub_eq_zero] at h0
        change π (J (x*y)) = x • π (J y) + y • π (J x)
        simpa [Algebra.smul_def, π, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.mkₐ_eq_mk] using h0 }
  have e := congrArg D.liftKaehlerDifferential h
  simp only [map_add,map_smul,Derivation.liftKaehlerDifferential_comp_D,map_zero] at e
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (a * J s + b * J t) = 0
  rw [map_add π, map_mul π, map_mul π]
  rw [Algebra.smul_def,Algebra.smul_def] at e
  simpa [D, π, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mkₐ_eq_mk] using e

variable [IsDomain R] [IsNoetherianRing R]

/-- Every relation is detected by the two coordinate directions. -/
theorem independent_pair (L : AffineAxis K s) (hs : s ≠ 0) (a b : R)
    (h : a • KaehlerDifferential.D K R s + b • KaehlerDifferential.D K R L.z = 0) :
    a = 0 ∧ b = 0 := by
  let σ : Polynomial K →ₐ[K] R := aeval L.z
  have hsec : L.proj.comp σ = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    simp [σ,L.coord]
  have sec (q : Polynomial K) : L.proj (σ q) = q := DFunLike.congr_fun hsec q
  let p := σ.comp L.proj
  have hp (x : R) : p (p x) = p x := congrArg σ (sec (L.proj x))
  have ps : p s = 0 := by change σ (L.proj s) = 0; rw [L.equation,map_zero]
  have pt : p L.z = L.z := by change aeval L.z (L.proj L.z) = _; rw [L.coord,aeval_X]
  have div (x : R) : ∃ w, x - p x = s * w := by
    apply (L.kernel _).mp
    rw [map_sub,show L.proj (p x) = L.proj x from sec _,sub_self]
  choose v hv using div
  let u : R →ₗ[K] R :=
    { toFun := v
      map_add' := by
        intro x y
        apply mul_left_cancel₀ hs
        rw [mul_add,← hv,← hv,← hv,map_add]
        abel
      map_smul' := by
        intro c x
        change v (c • x) = c • v x
        apply mul_left_cancel₀ hs
        rw [mul_smul_comm,← hv,← hv,Algebra.smul_def,Algebra.smul_def,map_mul,
          AlgHom.commutes,mul_sub] }
  have hu (x : R) : s * u x = x - p x := (hv x).symm
  have us : u s = 1 := mul_left_cancel₀ hs (by rw [hu,ps,sub_zero,mul_one])
  have ut : u L.z = 0 := mul_left_cancel₀ hs (by rw [hu,pt,sub_self,mul_zero])
  have u1 : u 1 = 0 := mul_left_cancel₀ hs (by rw [hu,map_one,sub_self,mul_zero])
  have proper : Ideal.span {s} ≠ (⊤ : Ideal R) := by
    intro ht
    have hm : (1 : R) ∈ Ideal.span {s} := by rw [ht]; exact Submodule.mem_top
    exact one_ne_zero ((map_one L.proj).symm.trans ((L.kernel 1).mpr
      (Ideal.mem_span_singleton.mp hm)))
  have test (d e : R) : a * d + b * e = 0 := by
    let δ : R →ₗ[K] R := e • (σ.toLinearMap.comp (derivative.comp L.proj.toLinearMap))
    have value (x : R) : δ x = e * σ (derivative (L.proj x)) := rfl
    have hd (x : R) : δ (p x) = δ x := by
      rw [value,value,show L.proj (p x) = L.proj x from sec _]
    have hm (x y : R) : δ (x*y) = p x * δ y + p y * δ x := by
      simp only [value,p,AlgHom.comp_apply,map_mul,derivative_mul,map_add]
      ring
    let J := jet s d u δ
    have step (k : ℕ) (x : R) : J (k+1) x = δ x + d * u x + s * J k (u x) := rfl
    have one (k : ℕ) : J k 1 = 0 := by
      have hδ : δ 1 = 0 := by simp [value]
      cases k with
      | zero => exact hδ
      | succ k => rw [step,hδ,u1,map_zero,mul_zero,mul_zero,zero_add,zero_add]
    have allmem : a * d + b * e ∈ ⨅ n : ℕ, (Ideal.span {s} : Ideal R) ^ n := by
      apply Ideal.mem_iInf.mpr
      intro n
      rw [Ideal.span_singleton_pow]
      cases n with
      | zero => rw [pow_zero]; exact Ideal.mem_span_singleton.mpr (one_dvd _)
      | succ n =>
        have js : J (n+1) s = d := by
          rw [step,us,one]
          simp [value,L.equation]
        have jt : J (n+1) L.z = e := by
          rw [step,ut,map_zero]
          simp [value,L.coord]
        have hm' := test_relation h (Ideal.span {s ^ (n+1)}) (J (n+1)) (one _)
          (fun x y => Ideal.mem_span_singleton.mpr (jet_rule p u δ hs hp hu hd hm d (n+1) x y))
        rw [js,jt] at hm'
        exact hm'
    rw [Ideal.iInf_pow_eq_bot_of_isDomain _ proper] at allmem
    exact Ideal.mem_bot.mp allmem
  exact ⟨by simpa using test 1 0, by simpa using test 0 1⟩

/-- The differentials of s and the chosen lift of X span after inverting
one element congruent to 1 on the whole line. -/
theorem frame_near [Algebra.EssFiniteType K R] (L : AffineAxis K s) (hs : s ≠ 0) :
    ∃ (g : R) (v : Fin 2 → KaehlerDifferential K R), s ∣ g - 1 ∧
      LinearIndependent R v ∧
      ∀ w, g • w ∈ Submodule.span R (Set.range v) := by
  let D := KaehlerDifferential.D K R
  let v : Fin 2 → KaehlerDifferential K R := ![D s, D L.z]
  let P := Submodule.span R (Set.range v)
  have li : LinearIndependent R v := by
    rw [Fintype.linearIndependent_iff]
    intro a h
    rw [Fin.sum_univ_two] at h
    obtain ⟨h0,h1⟩ := L.independent_pair hs (a 0) (a 1) h
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have ds : D s ∈ P := Submodule.subset_span (s := Set.range v) ⟨0,rfl⟩
  have dt : D L.z ∈ P := Submodule.subset_span (s := Set.range v) ⟨1,rfl⟩
  have poly (q : Polynomial K) : D (aeval L.z q) ∈ P := by
    refine q.induction_on' ?_ ?_
    · intro a b ha hb
      rw [map_add,map_add]
      exact P.add_mem ha hb
    · intro n c
      rw [← C_mul_X_pow_eq_monomial]
      induction n with
      | zero =>
        rw [pow_zero,mul_one,aeval_C,Derivation.map_algebraMap]
        exact P.zero_mem
      | succ n ih =>
        rw [pow_succ,← mul_assoc,map_mul,aeval_X,Derivation.leibniz]
        exact P.add_mem (P.smul_mem _ dt) (P.smul_mem _ ih)
  let I : Ideal R := Ideal.span {s}
  let T : Submodule R (KaehlerDifferential K R) := ⊤
  have gen : T ≤ P ⊔ I • T := by
    apply (KaehlerDifferential.span_range_derivation K R).ge.trans
    rw [Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    have sec : L.proj.comp (aeval L.z) = AlgHom.id K (Polynomial K) := by
      apply Polynomial.algHom_ext
      simp [L.coord]
    let y := aeval L.z (L.proj x)
    have hy : L.proj y = L.proj x := DFunLike.congr_fun sec (L.proj x)
    obtain ⟨w,hw⟩ := (L.kernel (x-y)).mp (by rw [map_sub,hy,sub_self])
    have eq : x = s*w + y := sub_eq_iff_eq_add.mp hw
    change D x ∈ P ⊔ I • T
    rw [eq,map_add,Derivation.leibniz]
    refine Submodule.mem_sup.mpr ⟨w • D s + D y,
      P.add_mem (P.smul_mem _ ds) (poly (L.proj x)),s • D w,?_,by abel⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_refl _)) Submodule.mem_top
  obtain ⟨g,hg,h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := I) (N := P) (N' := T) (P := T) (IsNoetherian.noetherian T) le_rfl gen
  exact ⟨g,v,Ideal.mem_span_singleton.mp hg,li,
    fun w => h (Submodule.smul_mem_pointwise_smul w g T Submodule.mem_top)⟩

end QHD.Log.AffineAxis

namespace QHD.AxisDifferentials

/-- Localizing the span already gives the entire localized module. -/
theorem basis_away {R : Type*} [CommRing R] {g : R}
    (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.Away g T]
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module T N] [IsScalarTower R T N]
    (f : M →ₗ[R] N) [IsLocalizedModule (Submonoid.powers g) f]
    (v : Fin 2 → M) (li : LinearIndependent R v)
    (scale : ∀ w, g • w ∈ Submodule.span R (Set.range v)) :
    Nonempty (Module.Basis (Fin 2) T N) := by
  let P := Submodule.span R (Set.range v)
  let S := Submonoid.powers g
  let i := f.comp P.subtype
  letI : IsLocalizedModule S i :=
    { map_units := fun a => IsLocalizedModule.map_units f a
      surj := by
        intro y
        obtain ⟨⟨w,t⟩,ht⟩ := IsLocalizedModule.surj S f y
        let a : S := ⟨g,1,pow_one g⟩
        refine ⟨⟨⟨g • w,scale w⟩,a*t⟩,?_⟩
        change (a*t) • y = f (g • w)
        rw [mul_smul,show t • y = f w from ht]
        exact (f.map_smul g w).symm
      exists_of_eq := by
        intro x y he
        obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists S f
          (x₁ := x.val) (x₂ := y.val)).mp he
        exact ⟨c,Subtype.ext hc⟩ }
  exact ⟨(Module.Basis.span li).ofIsLocalizedModule T S i⟩

end QHD.AxisDifferentials
