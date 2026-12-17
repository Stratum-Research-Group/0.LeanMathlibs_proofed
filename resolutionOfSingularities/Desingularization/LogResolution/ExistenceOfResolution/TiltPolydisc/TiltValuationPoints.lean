import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryValuationConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.TiltSeminormLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValuationPoints
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_valuation_points (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfValuation V := by
  intro hF1 n S' _ C' k L _ _ _ β w hw hp h1 hpos hlt
  have top : ∀ x : L, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hp0 : ((p : ℕ) : L) = 0 := by rw [← map_natCast β]; exact hp
  have : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  let _ := C'.τ.toAlgebra
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S' := C'.eft
  have : Algebra.EssFiniteType ℤ S' := Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S'
  let μ : L → ℝ≥0 := fun x => ⟨w.v x, w.nonneg x⟩
  have hμ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm μ := by
    refine ⟨NNReal.eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w), NNReal.eq w.one, fun x y => NNReal.eq ?_, fun x y => ?_⟩
    · exact w.mul x (top x) y (top y)
    · have h := w.add x (top x) y (top y)
      change μ (x + y) ≤ max (μ x) (μ y)
      rw [← NNReal.coe_le_coe, NNReal.coe_max]; exact h
  have h1' : ∀ s, μ (β s) ≤ 1 := fun s => by
    rw [← NNReal.coe_le_coe]; exact h1 s
  obtain ⟨τ', hτ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.exists_ringHom_realizing_seminorm V hF1 β μ hμ h1'
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ' = τ' (∏ l, C'.coord l ^ C'.α l) := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have hxν : (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ') : ℝ) = w.v (β (∏ l, C'.coord l ^ C'.α l)) := by
    rw [hx, hτ']; rfl
  refine ⟨τ', ⟨fun h0 => ?_, ?_⟩, fun s => by rw [hτ']; rfl⟩
  · rw [h0, map_zero] at hxν
    have : (0 : ℝ) = w.v (β (∏ l, C'.coord l ^ C'.α l)) := by simpa using hxν
    linarith
  · rw [← NNReal.coe_lt_coe, hxν, NNReal.coe_one]; exact hlt

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValuationPoints
