import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.KernelAndLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.LocalizedEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.UntiltPointOfEvaluation
section
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (A' : Subalgebra Λ K) (ξ : WittVector p O) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)]
  (η₀ : A' →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hΛ : ∀ a : Λ, η₀ (algebraMap Λ A' a) = algebraMap Λ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval_val (x : A') : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).seminorm (x : K) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η₀ x) : ℝ) := by
  obtain ⟨-, -, -, -, -, h6, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hD
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (show (x : K) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).R from _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2)]
  show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizedEval V A' ξ η₀ ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2⟩) : ℝ)) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizedEval_coe, h6]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval_val_mul {f b : K} (hf : f ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).R) (hb : b ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).seminorm (f * b) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).seminorm f * (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).seminorm b := by
  obtain ⟨-, -, h3, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hD
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hf, dif_pos hb, dif_pos (Subalgebra.mul_mem _ hf hb)]
  have e : (⟨f * b, Subalgebra.mul_mem _ hf hb⟩ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).R) = ⟨f, hf⟩ * ⟨b, hb⟩ := rfl
  rw [e, map_mul]
  exact_mod_cast h3 _ _

variable [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.exists_center_untiltPointOfEval {q₂ : Ideal A'} (hq₂ : q₂.IsPrime) (hlt : ∀ a : A', _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η₀ a) < 1 ↔ a ∈ q₂) :
    ∃ w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm Λ K, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).LiesOver w ∧ w.IsCentredAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₂) := by
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hD
  have hle1 : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ y ≤ 1 := fun y => by rw [← h6]; exact (h7 _).2 ⟨y, rfl⟩
  have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ 0 = 0 := by rw [← h6, map_zero]; exact (h5 0).2 rfl
  have hqk : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.kerEval V A' ξ η₀ ≤ q₂ := fun a ha =>
    (hlt a).1 (by rw [RingHom.mem_ker.mp ha, h0]; exact zero_lt_one)
  have hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₂ ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.localizationAt_antitone hqk
  obtain ⟨w, hwR, hwv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder Λ K p O V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ)
  refine ⟨w, ⟨hwR, hwv⟩, hwR ▸ hsub, fun f hf => ?_⟩
  obtain ⟨x, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A' q₂ hq₂ f hf
  have hb1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η₀ b) = 1 := le_antisymm (hle1 _) (not_lt.mp fun h => hb ((hlt b).1 h))
  have hvb : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval V A' ξ η₀ hD hΛ).seminorm (b : K) = 1 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval_val, hb1]; simp
  have hvf : w.v f = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η₀ x) := by
    rw [hwv, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval_val V A' ξ η₀ hD hΛ x, ← e,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.untiltPointOfEval_val_mul V A' ξ η₀ hD hΛ (hsub hf) (hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2)), hvb, mul_one]
  have hb0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
  have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₂) f ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q₂) (x : K) := by
    constructor
    · rintro ⟨-, hf0, hfi⟩
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2, by rw [← e]; exact mul_ne_zero hf0 hb0, ?_⟩
      rw [← e, mul_inv]
      exact Subalgebra.mul_mem _ hfi (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ hb)
    · rintro ⟨-, hx0, hxi⟩
      have hfx : f = (x : K) * (b : K)⁻¹ := by rw [← e, mul_assoc, mul_inv_cancel₀ hb0, mul_one]
      refine ⟨hf, fun h0 => hx0 (by rw [← e, h0, zero_mul]), ?_⟩
      rw [hfx, mul_inv, inv_inv]
      exact Subalgebra.mul_mem _ hxi (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2)
  rw [hvf]
  refine ⟨by exact_mod_cast hle1 _, ?_⟩
  have hc : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η₀ x) : ℝ) < 1) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ (η₀ x) < 1 := by exact_mod_cast Iff.rfl
  rw [hc, hlt, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.mem_nonUnitsIn_localizationAt_iff hq₂ x, hU]
  exact ⟨fun h => h.2, fun h => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ x.2, h⟩⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltCentersMatchPrimesGivenEvalSeminorm.UntiltPointOfEvaluation
