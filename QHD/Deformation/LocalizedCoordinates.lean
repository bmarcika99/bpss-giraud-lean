import QHD.Deformation.SmoothCharts
import Mathlib.Algebra.Module.FinitePresentation

/-! # From a basis of localized differentials to a smooth cover

If du, dv and dt form a basis at each prime off t, invert the coordinate
map there. Finite presentation descends the inverse up to a denominator.
Clearing both compositions gives a single denominator for the chart
and the parameter functional, including over rings with zero divisors. -/

noncomputable section

namespace QHD.Deformation

section Inverse

variable {R M N M' N' : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module R M'] [Module R N']
    [Module.Finite R M] [Module.FinitePresentation R N]

theorem clear_local_inverse (S : Submonoid R) (i : M →ₗ[R] M') (j : N →ₗ[R] N')
    [IsLocalizedModule S i] [IsLocalizedModule S j] (f : M →ₗ[R] N)
    (h : Function.Bijective (IsLocalizedModule.map S i j f)) :
    ∃ (s : S) (g : N →ₗ[R] M),
      (∀ x, g (f x) = s.val • x) ∧ (∀ y, f (g y) = s.val • y) := by
  let e := LinearEquiv.ofBijective (IsLocalizedModule.map S i j f) h
  have hf (x : M) : e (i x) = j (f x) := IsLocalizedModule.map_apply S i j f x
  obtain ⟨g,s,hg⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    S i (e.symm.toLinearMap.comp j)
  have he (y : N) : i (g y) = s.val • e.symm (j y) := LinearMap.congr_fun hg y
  have h₁ : i.comp (g.comp f) = i.comp (s.val • (LinearMap.id : M →ₗ[R] M)) := by
    apply LinearMap.ext
    intro x
    change i (g (f x)) = i (s.val • x)
    rw [he,← hf,e.symm_apply_apply,map_smul]
  have h₂ : j.comp (f.comp g) = j.comp (s.val • (LinearMap.id : N →ₗ[R] N)) := by
    apply LinearMap.ext
    intro y
    change j (f (g y)) = j (s.val • y)
    rw [← hf,he,map_smul,e.apply_symm_apply,map_smul]
  obtain ⟨a,ha⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S i _ _ h₁
  obtain ⟨b,hb⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S j _ _ h₂
  refine ⟨a*b*s,(a.val*b.val) • g,?_,?_⟩
  · intro x
    have hx : a.val • g (f x) = a.val • s.val • x := LinearMap.congr_fun ha x
    change (a.val*b.val) • g (f x) = (a.val*b.val*s.val) • x
    rw [mul_comm a.val b.val,mul_smul,hx,mul_smul,mul_smul]
  · intro y
    have hy : b.val • f (g y) = b.val • s.val • y := LinearMap.congr_fun hb y
    change f ((a.val*b.val) • g y) = (a.val*b.val*s.val) • y
    rw [map_smul,mul_smul,hy,mul_smul,mul_smul]

end Inverse

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B] {t : B}

def chartMap (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t u v : B) : (B × B × B) →ₗ[B] KaehlerDifferential K B where
  toFun x := x.1 • KaehlerDifferential.D K B u + x.2.1 • KaehlerDifferential.D K B v +
    x.2.2 • KaehlerDifferential.D K B t
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c x := by
    change (c*x.1) • KaehlerDifferential.D K B u +
        (c*x.2.1) • KaehlerDifferential.D K B v + (c*x.2.2) • KaehlerDifferential.D K B t =
      c • (x.1 • KaehlerDifferential.D K B u + x.2.1 • KaehlerDifferential.D K B v +
        x.2.2 • KaehlerDifferential.D K B t)
    simp only [mul_smul,smul_add]

/-- At each prime of the parameter complement the displayed map of
localized modules is an isomorphism. -/
def LocalCoordinates (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t : B) : Prop :=
  ∀ (p : Ideal B) [p.IsPrime], t ∉ p → ∃ u v : B,
    Function.Bijective (IsLocalizedModule.map p.primeCompl
      (LocalizedModule.mkLinearMap p.primeCompl (B × B × B))
      (LocalizedModule.mkLinearMap p.primeCompl (KaehlerDifferential K B)) (chartMap K t u v))

theorem LocalCoordinates.cover [Module.FinitePresentation B (KaehlerDifferential K B)]
    (h : LocalCoordinates K t) : SmoothCover K t := by
  unfold SmoothCover
  rw [Ideal.radical_eq_sInf,Submodule.mem_sInf]
  change ∀ p : Ideal B, p ∈ {J : Ideal B | Ideal.span (smoothDenominators K t) ≤ J ∧ J.IsPrime} → t ∈ p
  intro p hp
  have hp' : Ideal.span (smoothDenominators K t) ≤ p ∧ p.IsPrime := hp
  letI : p.IsPrime := hp'.2
  by_contra ht
  obtain ⟨u,v,e⟩ := h p ht
  obtain ⟨s,g,hg,hf⟩ := clear_local_inverse p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl (B × B × B))
    (LocalizedModule.mkLinearMap p.primeCompl (KaehlerDifferential K B)) (chartMap K t u v) e
  have hs : s.val ∉ p := s.property
  apply hs
  apply hp'.1
  apply Ideal.subset_span
  refine ⟨⟨u,v,?_⟩,(LinearMap.snd B B B).comp ((LinearMap.snd B B (B × B)).comp g),?_⟩
  · intro x
    let y := KaehlerDifferential.D K B x
    exact ⟨(g y).1,(g y).2.1,(g y).2.2,(hf y).symm⟩
  · have e₀ : chartMap K t u v (0,0,1) = KaehlerDifferential.D K B t := by
      simp [chartMap]
    change (g (KaehlerDifferential.D K B t)).2.2 = s.val
    rw [← e₀,hg]
    exact mul_one _

theorem LocalCoordinates.cover_of_essFiniteType [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    (h : LocalCoordinates K t) : SmoothCover K t := by
  letI := Module.finitePresentation_of_finite B (KaehlerDifferential K B)
  exact h.cover

end QHD.Deformation

#print axioms QHD.Deformation.clear_local_inverse
#print axioms QHD.Deformation.LocalCoordinates.cover
#print axioms QHD.Deformation.LocalCoordinates.cover_of_essFiniteType
