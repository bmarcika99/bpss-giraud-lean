import QHD.Geometry.CycleFlag

/-! # Constructing the filtration from the two normal symbols

On a component only the normal coefficient of the first map and the
restriction of the second map to normal fields are prescribed. Flatness
determines the missing tangential term, with its sign.
-/

noncomputable section

namespace QHD.Geometry
open QHD.Numerical

universe u v
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]

structure FlagRow (ι : Type v) [Fintype ι] [DecidableEq ι] (K : Type u) [Field K] where
  L : CycleFlag ι K
  S : CycleFlag ι K
  O : CycleFlag ι K
  a : FlagMap L S
  b : FlagMap S O
  flat : ∀ x, b.map (a.map x) = 0

namespace FlagRow
variable (R : FlagRow ι K) {D : ICycle ι} {i : ι} {c : K}

def row (h : 0 ≤ D) : LogRow K where
  L := R.L.piece D
  S := R.S.piece D
  O := R.O.piece D
  a := R.a.reduce h
  b := R.b.reduce h

theorem complex (h : 0 ≤ D) (x : R.L.piece D) :
    R.b.reduce h (R.a.reduce h x) = 0 := by
  obtain ⟨y,rfl⟩ := R.L.onto D x
  rw [R.a.reduce_project,R.b.reduce_project,R.flat,map_zero]

structure Symbols (D : ICycle ι) (i : ι) (c : K) where
  V : ModuleCat.{u} K
  l : R.L.Layer D i V
  s : R.S.Layer D i (V × V)
  o : R.O.Layer D i V
  first : ∀ x ∈ R.L.cut D, (s.read (R.a.map x)).1 = c • l.read x
  second : ∀ y ∈ R.S.cut D, (s.read y).1 = 0 → o.read (R.b.map y) = c • (s.read y).2

variable {R}

theorem Symbols.operators (C : R.Symbols D i c) (h : 0 ≤ D) (hc : c ≠ 0) :
    ∃ T : C.V →ₗ[K] C.V,
      (∀ x ∈ R.L.cut D, C.s.read (R.a.map x) = normalD0Linear c T (C.l.read x)) ∧
      (∀ y ∈ R.S.cut D, C.o.read (R.b.map y) = normalD1Linear c T (C.s.read y)) := by
  obtain ⟨g,hg,eg⟩ := C.l.lifts
  let T := (LinearMap.snd K C.V C.V).comp (C.s.read.comp (R.a.map.comp g))
  have ha (x : R.L.space) (hx : x ∈ R.L.cut D) :
      C.s.read (R.a.map x) = normalD0Linear c T (C.l.read x) := by
    have hu := (R.L.cut D).sub_mem hx (hg (C.l.read x))
    have hd := (C.l.detect _ hu).mpr (by rw [map_sub,eg,sub_self])
    have hv := (C.s.detect _ (R.a.preserves D h _ hu)).mp
      (R.a.preserves _ (h.trans (le_bump D i)) _ hd)
    rw [map_sub,map_sub,sub_eq_zero] at hv
    apply Prod.ext
    · exact C.first x hx
    · change (C.s.read (R.a.map x)).2 = (C.s.read (R.a.map (g (C.l.read x)))).2
      exact congrArg Prod.snd hv
  refine ⟨T,ha,?_⟩
  intro y hy
  let x := g (C.s.read y).1
  have hx : x ∈ R.L.cut D := hg _
  have hx' : C.l.read x = (C.s.read y).1 := eg _
  have he : C.s.read (R.a.map x) = (c • (C.s.read y).1,T (C.s.read y).1) := by
    rw [ha x hx,hx'] <;> rfl
  have hm := (R.S.cut D).sub_mem ((R.S.cut D).smul_mem c hy) (R.a.preserves D h x hx)
  have hz : (C.s.read (c • y - R.a.map x)).1 = 0 := by
    rw [map_sub,map_smul,he]
    exact sub_self _
  have hb := C.second _ hm hz
  rw [map_sub,map_smul,R.flat,sub_zero,map_smul,map_sub,map_smul,he] at hb
  change c • C.o.read (R.b.map y) = c • (c • (C.s.read y).2 - T (C.s.read y).1) at hb
  have ht := congrArg (fun z : C.V => c⁻¹ • z) hb
  change C.o.read (R.b.map y) = c • (C.s.read y).2 - T (C.s.read y).1
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using ht

section Bounded

variable {T : ICycle ι} {r : ι → ℕ → K} {allowed : ι → ℕ → Prop}

theorem Symbols.bounded_step (h : 0 ≤ D) (n : ℕ)
    (C : R.Symbols D i (r i n)) (hn : allowed i n) (hr : r i n ≠ 0)
    (prev : BoundedNormalFiltration r allowed (R.row h)) :
    BoundedNormalFiltration r allowed (R.row (h.trans (le_bump D i))) := by
  obtain ⟨T₀,ha,hb⟩ := C.operators h hr
  obtain ⟨l,el,hl⟩ := C.l.extension h
  obtain ⟨s,es,hs⟩ := C.s.extension h
  obtain ⟨o,eo,ho⟩ := C.o.extension h
  refine BoundedNormalFiltration.step (R.row (h.trans (le_bump D i)))
    (R.row h) prev i n hn C.V T₀ l s o
    (R.L.shrink D i h) (R.S.shrink D i h) (R.O.shrink D i h) el es eo ?_ ?_
    (R.a.natural h i) (R.b.natural h i) (R.complex (h.trans (le_bump D i)))
  · intro x
    obtain ⟨y,hy,rfl⟩ := C.l.onto x
    change R.a.reduce (h.trans (le_bump D i)) (l (C.l.read y)) =
      s (normalD0Linear (r i n) T₀ (C.l.read y))
    rw [hl y hy, R.a.reduce_project, ← ha y hy, hs _ (R.a.preserves D h y hy)]
  · intro x
    obtain ⟨y,hy,rfl⟩ := C.s.onto x
    change R.b.reduce (h.trans (le_bump D i)) (s (C.s.read y)) =
      o (normalD1Linear (r i n) T₀ (C.s.read y))
    rw [hs y hy, R.b.reduce_project, ← hb y hy, ho _ (R.b.preserves D h y hy)]

/-- At each addition the old multiplicity is strictly smaller than the
multiplicity of that component in the final cycle. -/
theorem bounded_filtration (R : FlagRow ι K) (hT : 0 ≤ T)
    (hr : ∀ i n, n < (T i).toNat → r i n ≠ 0)
    (symbols : ∀ D i, 0 ≤ D → (D i).toNat < (T i).toNat →
      Nonempty (R.Symbols D i (r i (D i).toNat))) :
    BoundedNormalFiltration r (fun i n => n < (T i).toNat) (R.row hT) := by
  refine induction_by_bumps (fun B => B ≤ T → ∀ hB : 0 ≤ B,
    BoundedNormalFiltration r (fun i n => n < (T i).toNat) (R.row hB))
    (fun _ _ => .empty _ R.L.initial R.S.initial R.O.initial) ?_ T hT le_rfl hT
  intro B j hB ih hBT _
  have he : B j + 1 ≤ T j := by simpa only [bump_same] using hBT j
  have hBj : 0 ≤ B j := hB j
  have hTj : 0 ≤ T j := hT j
  have hn : (B j).toNat < (T j).toNat := by omega
  obtain ⟨C⟩ := symbols B j hB hn
  exact C.bounded_step hB (B j).toNat hn (hr j _ hn)
    (ih ((le_bump B j).trans hBT) hB)


end Bounded

variable [Algebra ℚ K] {r : RCycle ι}

/-- The shift is the multiplicity already present just before adding i. -/
theorem Symbols.step (h : 0 ≤ D) (n : ℕ)
    (C : R.Symbols D i (algebraMap ℚ K (r i + n))) (hp : 0 < r i)
    (prev : NormalFiltration r (R.row h)) :
    NormalFiltration r (R.row (h.trans (le_bump D i))) := by
  exact NormalFiltration.ofBounded (r := r)
    (Symbols.bounded_step (r := fun i n => algebraMap ℚ K (r i + n))
      (allowed := fun _ _ => True) h n C trivial
      (shifted_residue_ne_zero (K := K) (r i) hp n) prev.toBounded)

theorem filtration (hp : ∀ i, 0 < r i)
    (symbols : ∀ D i, 0 ≤ D → Nonempty
      (R.Symbols D i (algebraMap ℚ K (r i + ((D i).toNat : ℚ)))))
    (h : 0 ≤ D) : NormalFiltration r (R.row h) :=
  NormalFiltration.ofBounded (r := r)
    (R.bounded_filtration (r := fun i n => algebraMap ℚ K (r i + n)) h
      (fun i n _ => shifted_residue_ne_zero (K := K) (r i) (hp i) n)
      (fun B i hB _ => symbols B i hB))

end FlagRow
end QHD.Geometry

#print axioms QHD.Geometry.FlagRow.Symbols.operators
#print axioms QHD.Geometry.FlagRow.filtration
