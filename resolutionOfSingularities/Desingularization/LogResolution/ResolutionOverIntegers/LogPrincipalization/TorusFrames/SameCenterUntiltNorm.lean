import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace UntiltNormLtOneIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem untiltFieldNorm_algebraMap (hCy : UntiltFieldIsValued Vp) {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (x : WittVector p O) :
    untiltFieldNorm Vp ξ (algebraMap (UntiltRing Vp ξ) (UntiltField Vp ξ) (Ideal.Quotient.mk _ x)) = untiltNorm Vp ξ x := by
  rw [(hCy ξ hξ).2.2.2.2.2.1, (hCy ξ hξ).1]

theorem v_constantCoeff_lt_one_of_mem_span {ξ₀ : WittVector p O} (hξ₀ : IsDistinguished Vp ξ₀) {z : WittVector p O}
    (hz : z ∈ Ideal.span {ξ₀}) :
    Vp.v (WittVector.constantCoeff z) < 1 := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [map_mul, Valuation.map_mul, constantCoeff_eq_coeff_zero ξ₀]
  calc Vp.v (WittVector.constantCoeff d) * Vp.v (ξ₀.coeff 0) ≤ 1 * Vp.v (ξ₀.coeff 0) :=
        mul_le_mul_of_nonneg_right (Vp.le_one _) (by positivity)
    _ < 1 := by rw [one_mul]; exact v_coeff_zero_lt_one_of_isDistinguished hξ₀

theorem v_neg_add_sub_mul_lt_one {x y z w : O} (h1 : Vp.v x < 1) (h2 : Vp.v y < 1) (h4 : Vp.v w < 1) :
    Vp.v (-x + y - z * w) < 1 := by
  have hzw : Vp.v (z * w) < 1 := by
    rw [Valuation.map_mul]
    calc Vp.v z * Vp.v w ≤ 1 * Vp.v w := mul_le_mul_of_nonneg_right (Vp.le_one _) (by positivity)
      _ < 1 := by rw [one_mul]; exact h4
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hzw)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h2)
  rwa [Valuation.map_neg]

end
end UntiltNormLtOneIdeal
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
