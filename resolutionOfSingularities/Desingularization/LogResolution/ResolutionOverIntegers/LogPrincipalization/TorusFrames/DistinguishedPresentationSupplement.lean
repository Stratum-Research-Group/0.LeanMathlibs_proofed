import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FrobeniusSurjectiveModP
import Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.NearnessOfBallPoints
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.SeminormOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormIntegerSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UntiltKernelSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.OpenBallLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentationSupplement
section
section
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}

variable {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.isChartLift_toAlgHom {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp Λ K} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id Λ K) P j τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom Λ K K) P j τ := hL

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.seminorm_presentation_eq_untiltNorm {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp Λ K} {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id Λ K) P j τ) (s : c.S) :
    P.seminorm ((c.σ s : c.A) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (c.C.equation p)) (j s) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.seminorm_algebraMap_eq_untiltNorm_of_isChartLift (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.isChartLift_toAlgHom hL) s
  simpa using h

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.presentation_mem_normLtOneIdeal_iff (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {j : c.S →+* WittVector p O}
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p)))
    (s : c.S) : c.σ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.normLtOneIdeal hCy hd c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing Vp c j) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (c.C.equation p)) (j s) < 1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.mem_normLtOneIdeal_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing_presentation, (hCy _ hd).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.isCenterOf_localizationAt_normLtOneIdeal (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp Λ K} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id Λ K) P j τ) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.normLtOneIdeal hCy hd c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing Vp c j))) := by
  set q := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.normLtOneIdeal hCy hd c.A (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.subalgebraToUntiltRing Vp c j) with hq
  have hA : ∀ a : c.A, (a : K) ∈ P.R ∧ P.seminorm a ≤ 1 := fun a => by
    have h := hL.1 a a.2
    simpa using h
  have hv : ∀ a : c.A, a ∈ q ↔ P.seminorm a < 1 := fun a => by
    obtain ⟨s, rfl⟩ := c.surj a
    rw [hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.presentation_mem_normLtOneIdeal_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltNormLtOneIdeal.seminorm_presentation_eq_untiltNorm hL s]; exact_mod_cast Iff.rfl
  have hb1 : ∀ b : c.A, b ∉ q → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b).2 (not_lt.1 fun h => hb ((hv b).2 h))
  have hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q ≤ P.R := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact (hA ⟨x, hx⟩).1
    · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.inv_mem_support_of_seminorm_eq_one hCy P (hA b).1 (hb1 b hb)).2.1
  have hfr : ∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q, ∃ a b : c.A, b ∉ q ∧ f * (b : K) = a ∧ P.seminorm f = P.seminorm a := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt c.A q inferInstance f hf
    refine ⟨a, b, hb, e, ?_⟩
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.seminorm_mul hCy P (hsub hf) (hA b).1
    rw [e, hb1 b hb, mul_one] at h
    exact h.symm
  refine ⟨hsub, fun f hf => ?_⟩
  obtain ⟨a, b, hb, e, hva⟩ := hfr f hf
  refine ⟨by rw [hva]; exact (hA a).2, ?_⟩
  constructor
  · rintro hlt ⟨-, hf0, hfi⟩
    obtain ⟨a', b', -, -, hva'⟩ := hfr f⁻¹ hfi
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.seminorm_mul hCy P (hsub hf) (hsub hfi)
    rw [mul_inv_cancel₀ hf0, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.seminorm_one hCy] at h
    have h1 : P.seminorm f⁻¹ ≤ 1 := by rw [hva']; exact (hA a').2
    nlinarith [_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.seminorm_nonneg P f, _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.seminorm_nonneg P f⁻¹]
  · intro hn
    by_contra hge
    apply hn
    have ha' : a ∉ q := fun h => hge (by rw [hva]; exact (hv a).1 h)
    have ha0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem ha'
    have hb0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
    have hx : f = a / b := by rw [eq_div_iff hb0, e]
    refine ⟨hf, ?_, ?_⟩
    · rw [hx]; exact div_ne_zero ha0 hb0
    · rw [hx, inv_div, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt _ _ b.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt _ _ ha')
end
end
end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DistinguishedPresentationSupplement
