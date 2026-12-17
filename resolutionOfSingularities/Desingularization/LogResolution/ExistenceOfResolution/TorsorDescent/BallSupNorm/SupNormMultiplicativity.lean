import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.BallPointCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SameGeometricCenter
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.OpenMoveValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAndNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallSupNormSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SupNormMultiplicativity
open scoped BigOperators NNReal
section

universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_div_eq_untiltNorm_of_subalgebraCorrespondsToBallPoint (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {n : ℕ} {π₀ : O} (hπ : V.v π₀ < 1)
    {h : MvPowerSeries (Fin n) (WittVector p O)} {A : Subalgebra k K'} {𝔭 : Ideal A} (h𝔭 : 𝔭.IsPrime)
    {G : K' → MvPowerSeries (Fin n) (WittVector p O)} {P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {ε : Fin n → O}
    {ψ₀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 ψ₀) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SubalgebraCorrespondsToBallPoint π₀ h A G P ψ₀) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SubalgebraCorrespondsToBallPoint π₀ h A G Q ψ)
    (hcR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭)) {u b : A} (hb : b ∉ 𝔭) :
    Q.seminorm ((u : K') / b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ (G u)) := by
  have hs := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.sameGeometricCenter_of_subalgebraCorrespondsToBallPoint hCy hπ h𝔭 hψ₀ hψ hP hQ hcR
  have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.isUnitIn_localizationAt (p := 𝔭) hb
  have hQb := hs.2.1.2 b hU.1
  have hQ1 : Q.seminorm b = 1 := le_antisymm hQb.1 (not_lt.1 fun hlt => hQb.2.1 hlt hU)
  have hf : (u : K') / b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureLocalization.mem_localizationAt_iff h𝔭).2 ⟨u, b, hb, rfl⟩
  have e : (u : K') / b * b = u := div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureLocalization.coe_ne_zero_of_notMem hb)
  have e2 : Q.seminorm u = Q.seminorm ((u : K') / b) := by
    calc Q.seminorm (u : K') = Q.seminorm ((u : K') / b * b) := by rw [e]
      _ = Q.seminorm ((u : K') / b) := by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_mul hCy Q (hs.2.1.1 hf) (hs.2.1.1 hU.1), hQ1, mul_one]
  rw [← e2]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq hCy (hQ.2.1 u.2) (hQ.2.2 u u.2 (hQ.2.1 u.2)) hQ.1
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.supNormMulOnOpenMoves_of_openMovesEqUnitBallPoints (k : Type u) [CommRing k] (hMB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMovesEqUnitBallPoints k) (hNP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsPosNormOfCenter k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupNormMulOnOpenMoves k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hAC hCy F₀ N? l X' hp hb J P R hJ hPt hR hcR hconst f hf g hg
  obtain ⟨A, 𝔭, h𝔭, rfl, n, π₀, h, G, hπ, hmul, ⟨ψ₀, hψ₀, hcP⟩, hmv, hball⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.exists_chart_subalgebraCorrespondsToBallPoints hMB hNP hloc hAC hCy X' hp hb hJ hPt hR hcR hconst
  have key : ∀ (u b : A), b ∉ 𝔭 → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.supNormOnOpenMoves N? X' P ((u : K') / b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.ballSupNorm V π₀ h (G u) := by
    intro u b hb
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.supNormOnOpenMoves _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.ballSupNorm
    congr 1
    ext t
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      rcases hQ with rfl | hmove
      · exact ⟨ψ₀, ⟨0, hψ₀⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_div_eq_untiltNorm_of_subalgebraCorrespondsToBallPoint hCy hπ h𝔭 hψ₀ hψ₀ hcP hcP hcR hb).symm⟩
      · obtain ⟨ε, ψ, hψ, hQc⟩ := hmv Q hmove
        exact ⟨ψ, ⟨ε, hψ⟩, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_div_eq_untiltNorm_of_subalgebraCorrespondsToBallPoint hCy hπ h𝔭 hψ₀ hψ hcP hQc hcR hb).symm⟩
    · rintro ⟨ψ, ⟨ε, hψ⟩, rfl⟩
      obtain ⟨Q, hQB, hQc⟩ := hball ε ψ hψ
      exact ⟨Q, hQB, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_div_eq_untiltNorm_of_subalgebraCorrespondsToBallPoint hCy hπ h𝔭 hψ₀ hψ hcP hQc hcR hb⟩
  obtain ⟨u, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureLocalization.mem_localizationAt_iff h𝔭).1 hf
  obtain ⟨u', b', hb', rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureLocalization.mem_localizationAt_iff h𝔭).1 hg
  have hbb : b * b' ∉ 𝔭 := fun h0 => (h𝔭.mem_or_mem h0).elim hb hb'
  have e : (u : K') / b * ((u' : K') / b') = ((u * u' : A) : K') / ((b * b' : A) : K') := by
    push_cast; rw [div_mul_div_comm]
  rw [e, key _ _ hbb, key u b hb, key u' b' hb', ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.ballSupNorm_mul V π₀ hπ h]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.ballSupNorm
  congr 1
  apply Set.image_congr
  rintro ψ ⟨ε, hψ⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (hmul u u.2 u' u'.2)
  have hd := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) ψ π₀ h hπ
  congr 1
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.2.2.2.1 _ _
    (Ideal.mem_span_singleton.2 ⟨ψ t, by rw [← map_mul, ← ht, map_sub]; rfl⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.SupNormMultiplicativity
