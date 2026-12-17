import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Normed.Field.Basic
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField

theorem norm_map_of_finite {F P : Type*} [Field F] [Finite F] [NormedField P] (ψ : F →+* P) {z : F}
    (hz : z ≠ 0) : ‖ψ z‖ = 1 := by
  have := Fintype.ofFinite F
  have h1 : z ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one z hz
  have h2 : ‖ψ z‖ ^ (Fintype.card F - 1) = 1 := by
    rw [← norm_pow, ← map_pow, h1, map_one, norm_one]
  have hq : Fintype.card F - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := F)
    omega
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq).1 h2

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SeparableBaseField
