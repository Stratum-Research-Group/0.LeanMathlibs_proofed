import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.ValuationOfTilt
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.exists_eq_mul_of_valuation_eq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {a b : O} (h : V.v a = V.v b) : ∃ u, b = a * u ∧ V.v u = 1 := by
  by_cases ha : a = 0
  · subst ha
    rw [map_zero] at h
    exact ⟨1, by rw [V.eq_zero b h.symm, zero_mul], map_one _⟩
  · obtain ⟨u, hu⟩ := V.dvd_of_le b a h.symm.le
    refine ⟨u, hu, ?_⟩
    have hva : V.v a ≠ 0 := fun h0 => ha (V.eq_zero a h0)
    have e : V.v b = V.v a * V.v u := by rw [hu, map_mul]
    rw [← h] at e
    exact mul_left_cancel₀ hva (e.symm.trans (mul_one _).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.valuation_eq_one_of_sub_one_lt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {c : O} (h : V.v (c - 1) < 1) : V.v c = 1 := by
  have e : c = 1 + (c - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact h), map_one]
end

variable (k : Type u) [CommRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.valuation_eq_of_isTiltAt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.ValuationEqOfIsTiltAt k := by
  intro K' _ _ p _ O _ _ _ V _ hCy P x a b ⟨h, ha⟩ ⟨h', hb⟩
  obtain ⟨-, hdom, -⟩ := hCy P.ξ P.dist
  have e : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p a)) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b)) := by
    rw [← ha, ← hb]
  have e2 := IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) e
  have hmem := Ideal.Quotient.eq.mp e2
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) P.ξ P.dist
  rw [← hN.1 a, ← hN.1 b]
  exact hN.2.2.2.2.2.2.1 _ _ hmem

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.ValuationOfTilt
