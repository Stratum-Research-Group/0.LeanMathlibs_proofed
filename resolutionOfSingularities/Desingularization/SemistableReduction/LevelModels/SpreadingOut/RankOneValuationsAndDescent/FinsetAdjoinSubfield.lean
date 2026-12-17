import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationUniformizerPower
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk] {g : ValuedGround kk}

theorem DiscretelyValuedSubfield.exists_subfield_le_and_finset_subset (L : DiscretelyValuedSubfield g) (s : Finset g.Eb) : ∃ L' : DiscretelyValuedSubfield g, L.E ≤ L'.E ∧ ∀ c ∈ s, c ∈ L'.E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s _ ih =>
    obtain ⟨L₁, h01, h1⟩ := ih
    obtain ⟨L₂, h12, ha⟩ := L₁.exists_subfield_le_and_mem a
    refine ⟨L₂, h01.trans h12, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact h12 (h1 x hx)

theorem DiscretelyValuedSubfield.exists_subfield_eq_of_le_of_eq_adjoin_finset (L' : DiscretelyValuedSubfield g) (E : IntermediateField kk g.Eb) (h0 : g.E₀ ≤ E) (h1 : E ≤ L'.E)
    (hfin : ∃ s : Finset g.Eb, E = IntermediateField.adjoin kk ((g.E₀ : Set g.Eb) ∪ (s : Set g.Eb))) :
    ∃ L : DiscretelyValuedSubfield g, L.E = E := by
  classical
  have hex : ∃ k : ℕ, ∃ x ∈ E, x ≠ 0 ∧ g.vE x < 1 ∧ g.vE x = g.vE L'.ϖ ^ k := by
    obtain ⟨k, hk⟩ := L'.exists_valuation_eq_uniformizer_pow g.π (h1 (h0 g.π_mem)) g.π_ne g.π_lt.le
    exact ⟨k, g.π, h0 g.π_mem, g.π_ne, g.π_lt, hk⟩
  obtain ⟨x₀, hx₀, hx₀0, hx₀1, hx₀k⟩ := Nat.find_spec hex
  refine ⟨⟨E, h0, hfin, x₀, hx₀, hx₀0, hx₀1, ?_⟩, rfl⟩
  intro x hx hx1
  by_cases hx0 : x = 0
  · exact ⟨0, E.zero_mem, by simp, by rw [hx0, mul_zero]⟩
  obtain ⟨k, hk⟩ := L'.exists_valuation_eq_uniformizer_pow x (h1 hx) hx0 hx1.le
  have hkk : Nat.find hex ≤ k := Nat.find_min' hex ⟨x, hx, hx0, hx1, hk⟩
  have hle : g.vE x ≤ g.vE x₀ := by
    rw [hk, hx₀k]
    exact pow_le_pow_of_le_one zero_le' L'.lt.le hkk
  refine ⟨x₀⁻¹ * x, mul_mem (inv_mem hx₀) hx, ?_, by rw [mul_inv_cancel_left₀ hx₀0]⟩
  rw [map_mul, map_inv₀]
  have hv0 : g.vE x₀ ≠ 0 := (Valuation.ne_zero_iff _).mpr hx₀0
  rw [inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hv0), mul_one]
  exact hle

theorem DiscretelyValuedSubfield.exists_subfield_eq_adjoin_finset (g : ValuedGround kk) (s : Finset g.Eb) :
    ∃ L : DiscretelyValuedSubfield g, L.E = IntermediateField.adjoin kk ((g.E₀ : Set g.Eb) ∪ (s : Set g.Eb)) := by
  obtain ⟨L', h0, hs⟩ := (DiscretelyValuedSubfield.bot g).exists_subfield_le_and_finset_subset s
  refine L'.exists_subfield_eq_of_le_of_eq_adjoin_finset _ ?_ ?_ ⟨s, rfl⟩
  · exact fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x (hx | hx)
    · exact h0 hx
    · exact hs x hx

end Desingularization.SemistableReduction.LevelSubrings
