import QHD.GoodCharacteristic.NormalFiltration
import QHD.Geometry.ResidueFiltration

/-! # Construct a finite normal filtration from the actual layer symbols

The multiplicity bound is retained in the induction. In particular no
nonvanishing assertion is made for shifts beyond the final cycle. -/

noncomputable section

namespace QHD.Geometry.FlagRow
open QHD.Numerical

universe u v
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
    {R : FlagRow ι K} {D T : ICycle ι} {i : ι}
    {r : ι → ℕ → K} {allowed : ι → ℕ → Prop}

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

end QHD.Geometry.FlagRow
