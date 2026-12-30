import QHD.Geometry.ExactDimensions
import QHD.Numerical.ResolutionWeights
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit

/-! # Prescribing a direction in each component space

Add one unknown scalar for each component. The component restrictions
detect the zero section, so a nonzero solution has a nonzero scalar.
Connectivity will propagate this to all scalars.
-/

namespace QHD.Geometry
open QHD.Numerical

universe u v w z

variable {ι : Type v} [Fintype ι] {K : Type u} [Field K]

theorem trace_scalars {G : Type w} [AddCommGroup G] [Module K G] [FiniteDimensional K G]
    {N : ι → Type z} [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]
    [∀ i, FiniteDimensional K (N i)]
    (p : ∀ i, G →ₗ[K] N i) (s : ∀ i, N i)
    (det : ∀ x, (∀ i, p i x = 0) → x = 0)
    (dim : (∑ i, Module.finrank K (N i)) < Module.finrank K G + Fintype.card ι) :
    ∃ (x : G) (c : ι → K), (∃ i, c i ≠ 0) ∧ ∀ i, p i x = c i • s i := by
  let L : (G × (ι → K)) →ₗ[K] (∀ i, N i) := {
    toFun := fun a i => p i a.1 - a.2 i • s i
    map_add' := by
      intro a b
      funext i
      change p i (a.1 + b.1) - (a.2 i + b.2 i) • s i =
        (p i a.1 - a.2 i • s i) + (p i b.1 - b.2 i • s i)
      rw [map_add,add_smul]
      abel
    map_smul' := by
      intro c a
      funext i
      change p i (c • a.1) - (c * a.2 i) • s i = c • (p i a.1 - a.2 i • s i)
      rw [map_smul,mul_smul,smul_sub] }
  by_contra bad
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm ?_ bot_le
    rintro ⟨x,c⟩ h
    have hL : L (x,c) = 0 := LinearMap.mem_ker.mp h
    have e : ∀ i, p i x = c i • s i := fun i =>
      sub_eq_zero.mp (show p i x - c i • s i = 0 from congrFun hL i)
    have hc (i : ι) : c i = 0 := by
      by_contra hn
      exact bad ⟨x,c,⟨i,hn⟩,e⟩
    have hx : x = 0 := det x (fun i => by rw [e,hc,zero_smul])
    exact (Submodule.mem_bot _).mpr (Prod.ext hx (funext hc))
  have h := image_le_of_injective L inj
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype] at h
  exact (not_lt_of_ge h) dim

theorem trace_scalars_nonzero [DecidableEq ι] {M : Intersection ι}
    (conn : M.CutConnected) {c : ι → K} (nz : ∃ i, c i ≠ 0)
    (propagate : ∀ i j, M.Adjacent i j → c i ≠ 0 → c j ≠ 0) :
    ∀ i, c i ≠ 0 := by
  classical
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  obtain ⟨k,hk⟩ := nz
  have hs : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  have hall : S = Finset.univ := by
    by_contra hn
    obtain ⟨i,hi,j,hj,he⟩ := conn S hs hn
    have ne : i ≠ j := fun e => hj (e ▸ hi)
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      propagate i j ⟨ne,he⟩ (Finset.mem_filter.mp hi).2⟩)
  intro i
  have hi : i ∈ S := by rw [hall]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

end QHD.Geometry
