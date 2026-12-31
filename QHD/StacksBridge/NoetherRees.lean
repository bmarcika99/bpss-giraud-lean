import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The finite type algebra of the two systems of generators

A subquotient annihilated by all vertical generators has bounded vertical
support, uniformly in the horizontal degree. We prove this using the
ascending chain of ideals obtained by truncating the subquotient.
-/

noncomputable section

open scoped Pointwise
open AddMonoidAlgebra

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]

abbrev Grid (K : Type*) (R : Type*) [Field K] [CommRing R] [Algebra K R] :=
  ℕ → ℕ → Submodule K R

def blocks (K : Type*) [Field K] [Algebra K R] (a b : Finset R) : Grid K R :=
  fun p q => (Submodule.span K (a : Set R)) ^ p * (Submodule.span K (b : Set R)) ^ q

def Stable (a b : Finset R) (C : Grid K R) : Prop :=
  (∀ x ∈ a, ∀ p q, ∀ z ∈ C p q, x * z ∈ C (p + 1) q) ∧
  (∀ x ∈ b, ∀ p q, ∀ z ∈ C p q, x * z ∈ C p (q + 1))

theorem blocks_stable (a b : Finset R) : Stable a b (blocks K a b) := by
  constructor
  · intro x hx p q z hz
    unfold blocks at *
    rw [pow_succ', mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.subset_span (show x ∈ (a : Set R) from hx)) hz
  · intro x hx p q z hz
    unfold blocks at *
    rw [pow_succ', mul_left_comm]
    exact Submodule.mul_mem_mul (Submodule.subset_span (show x ∈ (b : Set R) from hx)) hz

theorem finite_powers (a : Finset R) (p : ℕ) : ((a : Set R) ^ p).Finite := by
  induction p with
  | zero =>
    rw [pow_zero]
    exact Set.finite_singleton 1
  | succ p ih =>
    rw [pow_succ]
    exact ih.mul a.finite_toSet

theorem blocks_finite (a b : Finset R) (p q : ℕ) :
    Module.Finite K (blocks K a b p q) := by
  unfold blocks
  rw [Submodule.span_pow, Submodule.span_pow, Submodule.span_mul_span]
  exact Module.Finite.span_of_finite K ((finite_powers a p).mul (finite_powers b q))

abbrev BiRing (R : Type*) [CommRing R] := AddMonoidAlgebra R (ℕ × ℕ)

def generators (a b : Finset R) : Set (BiRing R) :=
  single (1, 0) '' (a : Set R) ∪ single (0, 1) '' (b : Set R)

def part (S : Subalgebra K (BiRing R)) (d : ℕ × ℕ) : Submodule K R where
  carrier := {z | single d z ∈ S}
  zero_mem' := by change single d (0 : R) ∈ S; rw [single_zero]; exact S.zero_mem
  add_mem' := by
    intro x y hx hy
    change single d (x + y) ∈ S
    rw [single_add]
    exact S.add_mem hx hy
  smul_mem' := by
    intro r x hx
    change single d (r • x) ∈ S
    rw [← smul_single]
    exact S.smul_mem hx r

theorem part_mul {S : Subalgebra K (BiRing R)} {d e : ℕ × ℕ}
    {U V : Submodule K R} (h : U ≤ part S d) (k : V ≤ part S e) :
    U * V ≤ part S (d + e) := by
  refine Submodule.mul_le.mpr fun x hx y hy => ?_
  change single (d + e) (x * y) ∈ S
  rw [← single_mul_single]
  exact S.mul_mem (h hx) (k hy)

theorem part_pow {S : Subalgebra K (BiRing R)} {d : ℕ × ℕ}
    {U : Submodule K R} (h : U ≤ part S d) (n : ℕ) : U ^ n ≤ part S (n • d) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hx
    exact S.algebraMap_mem r
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact part_mul ih h

theorem blocks_part (a b : Finset R) (p q : ℕ) :
    blocks K a b p q ≤ part (Algebra.adjoin K (generators a b)) (p, q) := by
  let S := Algebra.adjoin K (generators a b)
  have h : Submodule.span K (a : Set R) ≤ part S (1, 0) := by
    refine Submodule.span_le.mpr fun x hx => ?_
    change single (1, 0) x ∈ Algebra.adjoin K (generators a b)
    apply Algebra.subset_adjoin
    exact Or.inl ⟨x, hx, rfl⟩
  have k : Submodule.span K (b : Set R) ≤ part S (0, 1) := by
    refine Submodule.span_le.mpr fun x hx => ?_
    change single (0, 1) x ∈ Algebra.adjoin K (generators a b)
    apply Algebra.subset_adjoin
    exact Or.inr ⟨x, hx, rfl⟩
  have e : p • ((1, 0) : ℕ × ℕ) + q • ((0, 1) : ℕ × ℕ) = (p, q) := by
    ext <;> simp [nsmul_eq_mul]
  have u := part_mul (part_pow h p) (part_pow k q)
  rw [e] at u
  exact u

def cutoff (C D : Grid K R) (N : ℕ) : Submodule K (BiRing R) where
  carrier := {f | ∀ p q, f.coeff (p, q) ∈ C p q ∧ (N < q → f.coeff (p, q) ∈ D p q)}
  zero_mem' := fun p q => ⟨(C p q).zero_mem, fun _ => (D p q).zero_mem⟩
  add_mem' := fun {f g} hf hg p q =>
    ⟨(C p q).add_mem (hf p q).1 (hg p q).1,
      fun h => (D p q).add_mem ((hf p q).2 h) ((hg p q).2 h)⟩
  smul_mem' := fun r f hf p q =>
    ⟨(C p q).smul_mem r (hf p q).1, fun h => (D p q).smul_mem r ((hf p q).2 h)⟩

variable {a b : Finset R} {C D : Grid K R}

def Kills (b s : Finset R) (C D : Grid K R) : Prop :=
  ∀ x ∈ b, x ∉ s → ∀ p q, ∀ z ∈ C p q, x * z ∈ D p (q + 1)

theorem cutoff_generator (hc : Stable a b C) (hd : Stable a b D)
    (hk : Kills b ∅ C D) (N : ℕ) {g : BiRing R} (hg : g ∈ generators a b)
    {f : BiRing R} (hf : f ∈ cutoff C D N) : g * f ∈ cutoff C D N := by
  change ∀ p q, f.coeff (p, q) ∈ C p q ∧ (N < q → f.coeff (p, q) ∈ D p q) at hf
  intro p q
  rcases hg with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · cases p with
    | zero =>
      have e : (single (1, 0) x * f).coeff (0, q) = 0 := by
        apply coeff_single_mul_of_forall_add_ne
        intro d h
        have t : 1 + d.1 = 0 := congrArg Prod.fst h
        omega
      rw [e]
      exact ⟨(C 0 q).zero_mem, fun _ => (D 0 q).zero_mem⟩
    | succ p =>
      have e : (single (1, 0) x * f).coeff (p + 1, q) = x * f.coeff (p, q) := by
        have t : ((1, 0) : ℕ × ℕ) + (p, q) = (p + 1, q) := by
          change (1 + p, 0 + q) = _
          rw [Nat.add_comm 1 p, zero_add]
        exact t ▸ coeff_single_mul_add f x (1, 0) (p, q)
      rw [e]
      exact ⟨hc.1 x hx p q _ (hf p q).1, fun h => hd.1 x hx p q _ ((hf p q).2 h)⟩
  · cases q with
    | zero =>
      have e : (single (0, 1) x * f).coeff (p, 0) = 0 := by
        apply coeff_single_mul_of_forall_add_ne
        intro d h
        have t : 1 + d.2 = 0 := congrArg Prod.snd h
        omega
      rw [e]
      exact ⟨(C p 0).zero_mem, fun _ => (D p 0).zero_mem⟩
    | succ q =>
      have e : (single (0, 1) x * f).coeff (p, q + 1) = x * f.coeff (p, q) := by
        have t : ((0, 1) : ℕ × ℕ) + (p, q) = (p, q + 1) := by
          change (0 + p, 1 + q) = _
          rw [zero_add, Nat.add_comm 1 q]
        exact t ▸ coeff_single_mul_add f x (0, 1) (p, q)
      rw [e]
      exact ⟨hc.2 x hx p q _ (hf p q).1,
        fun _ => hk x hx (Finset.notMem_empty _) p q _ (hf p q).1⟩

theorem cutoff_mul (hc : Stable a b C) (hd : Stable a b D)
    (hk : Kills b ∅ C D) (N : ℕ) {g : BiRing R}
    (hg : g ∈ Algebra.adjoin K (generators a b)) :
    ∀ f ∈ cutoff C D N, g * f ∈ cutoff C D N := by
  induction hg using Algebra.adjoin_induction with
  | mem z hz => exact fun _ hf => cutoff_generator hc hd hk N hz hf
  | algebraMap r =>
    intro f hf
    rw [← Algebra.smul_def]
    exact (cutoff C D N).smul_mem r hf
  | add x y _ _ hx hy =>
    intro f hf
    rw [add_mul]
    exact (cutoff C D N).add_mem (hx f hf) (hy f hf)
  | mul x y _ _ hx hy =>
    intro f hf
    rw [mul_assoc]
    exact hx _ (hy f hf)

def cuts (hc : Stable a b C) (hd : Stable a b D) (hk : Kills b ∅ C D) :
    ℕ →o Ideal (Algebra.adjoin K (generators a b)) where
  toFun N :=
    { carrier := {g : Algebra.adjoin K (generators a b) | g.val ∈ cutoff C D N}
      zero_mem' := (cutoff C D N).zero_mem
      add_mem' := fun hx hy => (cutoff C D N).add_mem hx hy
      smul_mem' := fun r f hf => cutoff_mul hc hd hk N r.property f.val hf }
  monotone' := by
    intro m n h f hf p q
    exact ⟨(hf p q).1, fun w => (hf p q).2 (lt_of_le_of_lt h w)⟩

/-- Noetherianity bounds the vertical support independently of p. -/
theorem vertical_bound (hc : Stable a b C) (hd : Stable a b D) (hk : Kills b ∅ C D)
    (hC : C ≤ blocks K a b) (hD : D ≤ C) :
    ∃ N, ∀ p q, N ≤ q → C p q = D p q := by
  let S := Algebra.adjoin K (generators a b)
  have hfin : (generators a b).Finite :=
    (a.finite_toSet.image _).union (b.finite_toSet.image _)
  letI : Algebra.FiniteType K S := Algebra.FiniteType.adjoin_of_finite hfin
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K S
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian S S) (cuts hc hd hk)
  refine ⟨N + 1, fun p q hq => le_antisymm ?_ (hD p q)⟩
  intro z hz
  let g : S := ⟨single (p, q) z, blocks_part a b p q (hC p q hz)⟩
  have hg : g ∈ cuts hc hd hk q := by
    intro i j
    change (single (p, q) z).coeff (i, j) ∈ C i j ∧
      (q < j → (single (p, q) z).coeff (i, j) ∈ D i j)
    by_cases e : (p, q) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp [hz]
    · have hzero : (single (p, q) z).coeff (i, j) = 0 := by
        rw [coeff_single, Finsupp.single_apply, if_neg e]
      rw [hzero]
      exact ⟨(C i j).zero_mem, fun _ => (D i j).zero_mem⟩
  rw [← hN q (by omega)] at hg
  have w : (single (p, q) z).coeff (p, q) ∈ D p q := (hg p q).2 hq
  simpa using w

end QHD.StacksBridge.Noether
