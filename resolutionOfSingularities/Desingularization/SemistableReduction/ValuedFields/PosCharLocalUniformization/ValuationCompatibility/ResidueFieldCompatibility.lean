import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.BlowupCompatibility
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def linkOfEdgeIntersectionClass (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → inducedResidueFieldMap p w W (grothendieckGroup C x W θ)

theorem compatibility_of_residueField_eq (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (h0 : linkOfEdgeIntersectionClass p w C) : linkOfEdgeIntersection p w C := by
  intro hp hS r s x W θ K hsh hK u hu hu1 hsum
  have : CharP Ω p := hS.1
  have : Fact p.Prime := ⟨hp⟩
  have hW1 := valuation_eq_one w hsh
  have hWJ : ∀ J : Fin s → Fin p, w (uniformizerMonomial W J) = 1 := by
    intro J
    simp [uniformizerMonomial, map_prod, map_pow, hW1]
  have happ : ∀ J, ∃ b ∈ grothendieckGroup C x W θ, w (u J - b) < 1 := by
    intro J
    have hmem : u J ∈ henselization w (grothendieckGroup C x W θ) := by
      rw [← hK]
      exact hu J
    exact hmem.2 1 one_pos
  choose b hb hb1 using happ
  have hbw : ∀ J, w (b J) ≤ 1 := by
    intro J
    have heq : b J = u J - (u J - b J) := by ring
    rw [heq]
    exact w.map_sub_le (hu1 J) (hb1 J).le
  have hbsum : w (∑ J, uniformizerMonomial W J * b J ^ p) < 1 := by
    have heq : ∑ J, uniformizerMonomial W J * b J ^ p =
        ∑ J, uniformizerMonomial W J * u J ^ p - ∑ J, uniformizerMonomial W J * (u J - b J) ^ p := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [sub_pow_char]
      ring
    rw [heq, sub_eq_add_neg]
    refine w.map_add_lt hsum ?_
    rw [w.map_neg]
    refine w.map_sum_lt one_ne_zero fun J _ => ?_
    rw [map_mul, hWJ, one_mul, map_pow]
    exact pow_lt_one₀ zero_le (hb1 J) hp.ne_zero
  have hfin := h0 hp hS r s x W θ hsh b hb hbw hbsum
  intro J
  have heq : u J = b J + (u J - b J) := by ring
  rw [heq]
  exact w.map_add_lt (hfin J) (hb1 J)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm
