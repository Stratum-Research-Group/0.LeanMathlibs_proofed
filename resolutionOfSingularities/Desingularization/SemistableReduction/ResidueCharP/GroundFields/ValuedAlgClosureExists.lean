import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.ValuedAlgClosure
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.DiscreteNormedCompletion
import Desingularization.SemistableReduction.ResidueCharP.GroundFields.AdicCompletionNorm
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
universe u

def valuedAlgClosureOfNormedField {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (B : DiscreteNormedCompletion (FractionRing O)) (ϖ : O) (hϖ : Irreducible ϖ)
    (ht : B.t = algebraMap O (FractionRing O) ϖ)
    (hO1 : ∀ a : O, ‖B.ι (algebraMap O (FractionRing O) a)‖ ≤ 1)
    (hO2 : ∀ a : O, ‖B.ι (algebraMap O (FractionRing O) a)‖ < 1 ↔ a ∈ IsLocalRing.maximalIdeal O)
    (hO3 : ∀ f : FractionRing O, ‖B.ι f‖ ≤ 1 → ∃ a : O, algebraMap O (FractionRing O) a = f) : ValuedAlgClosure O where
  Eb := AlgebraicClosure (FractionRing O)
  vE := B.valuation
  cnt := B.countable_range_valuation
  ι := (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).comp (algebraMap O (FractionRing O))
  inj := (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).injective.comp (IsFractionRing.injective O (FractionRing O))
  F₀ := (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).fieldRange
  frac x := by
    constructor
    · intro hx
      obtain ⟨r, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) r
      exact ⟨a, b, nonZeroDivisors.ne_zero hb, map_div₀ _ _ _⟩
    · rintro ⟨a, b, -, rfl⟩
      exact RingHom.mem_fieldRange.2 ⟨algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) b, map_div₀ _ _ _⟩
  algc := DiscreteNormedCompletion.isAlgebraic_fieldRange_algebraMap (FractionRing O)
  le1 a := by
    have e : ((B.valuation (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O)) (algebraMap O (FractionRing O) a)) : ℝ≥0) : ℝ) =
        ‖B.ι (algebraMap O (FractionRing O) a)‖ := B.coe_valuation_algebraMap _
    constructor
    · show B.valuation (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O)) (algebraMap O (FractionRing O) a)) ≤ 1
      rw [← NNReal.coe_le_coe, e, NNReal.coe_one]; exact hO1 a
    · show B.valuation (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O)) (algebraMap O (FractionRing O) a)) < 1 ↔ _
      rw [← NNReal.coe_lt_coe, e, NNReal.coe_one]; exact hO2 a
  int x hx hle := by
    obtain ⟨r, rfl⟩ := RingHom.mem_fieldRange.1 hx
    rw [← NNReal.coe_le_coe, DiscreteNormedCompletion.coe_valuation_algebraMap, NNReal.coe_one] at hle
    obtain ⟨a, rfl⟩ := hO3 r hle
    exact ⟨a, rfl⟩
  ϖ := ϖ
  irr := hϖ
  nrm := by
    show ((B.valuation (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O)) (algebraMap O (FractionRing O) ϖ)) : ℝ≥0) : ℝ) = _
    rw [← ht, DiscreteNormedCompletion.coe_valuation_algebraMap, B.h3]
  disc x hx hx0 := by
    obtain ⟨r, rfl⟩ := RingHom.mem_fieldRange.1 hx
    show ∃ n : ℤ, B.valuation _ = B.valuation (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O)) (algebraMap O (FractionRing O) ϖ)) ^ n
    rw [← ht]
    exact B.exists_valuation_algebraMap_eq_uniformizer_zpow r (fun h => hx0 (by rw [h, map_zero]))

theorem valuedAlgClosure_nonempty (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Nonempty (ValuedAlgClosure O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact ⟨valuedAlgClosureOfNormedField (discreteNormedCompletionOfDvr O ϖ hϖ) ϖ hϖ (discreteNormedCompletionOfDvr_uniformizer O ϖ hϖ) (discreteNormedCompletionOfDvr_norm_le_one O ϖ hϖ) (discreteNormedCompletionOfDvr_norm_lt_one_iff O ϖ hϖ) (exists_eq_of_discreteNormedCompletionOfDvr_norm_le_one O ϖ hϖ)⟩

end Desingularization.SemistableReduction.LevelIdeals.ValuedAlgebraicClosure
