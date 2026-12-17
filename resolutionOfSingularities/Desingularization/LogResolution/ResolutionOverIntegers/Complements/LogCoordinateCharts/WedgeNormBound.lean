import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CotangentClassGradient
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.CotangentGradient
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPolynomial NNReal Matrix

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def untiltRingValuation (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (hC : UntiltFieldIsValued V) (hD : IsDistinguished V ξ) :
    Valuation (UntiltRing V ξ) ℝ≥0 :=
  letI : IsDomain (UntiltRing V ξ) := (hC ξ hD).2.1
  { toFun := untiltRingNorm V ξ
    map_zero' := by
      rw [← (hC ξ hD).2.2.2.2.2.1, map_zero]
      exact ((hC ξ hD).2.2.2.2.1 0).2 rfl
    map_one' := by
      rw [← (hC ξ hD).2.2.2.2.2.1, map_one]
      have h := (hC ξ hD).2.2.1 1 1
      rw [mul_one] at h
      have hne : untiltFieldNorm V ξ 1 ≠ 0 := fun h0 => one_ne_zero (((hC ξ hD).2.2.2.2.1 1).1 h0)
      exact mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)
    map_mul' := fun x y => by
      rw [← (hC ξ hD).2.2.2.2.2.1, ← (hC ξ hD).2.2.2.2.2.1, ← (hC ξ hD).2.2.2.2.2.1, map_mul]
      exact (hC ξ hD).2.2.1 _ _
    map_add_le_max' := fun x y => by
      rw [← (hC ξ hD).2.2.2.2.2.1, ← (hC ξ hD).2.2.2.2.2.1, ← (hC ξ hD).2.2.2.2.2.1, map_add]
      exact (hC ξ hD).2.2.2.1 _ _ }

theorem untiltRingValuation_apply (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (hC : UntiltFieldIsValued V) (hD : IsDistinguished V ξ)
    (x : UntiltRing V ξ) :
    untiltRingValuation V ξ hC hD x = untiltRingNorm V ξ x := rfl

theorem untiltRingValuation_le_one (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (hC : UntiltFieldIsValued V) (hD : IsDistinguished V ξ)
    (x : UntiltRing V ξ) :
    untiltRingValuation V ξ hC hD x ≤ 1 := by
  rw [untiltRingValuation_apply, ← (hC ξ hD).2.2.2.2.2.1]
  exact ((hC ξ hD).2.2.2.2.2.2 _).2 ⟨x, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.CotangentGradient
