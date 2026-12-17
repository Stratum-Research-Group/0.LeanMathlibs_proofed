import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UnitBallSubalgebraSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LiftedIdealNormBallConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FiniteNormalizationCase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace LiftedIdealNormBounds
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement

theorem chartAxioms_and_properties_of_isNoetherianRing (k : Type u) [CommRing k] [IsNoetherianRing k] : ChartAxioms k ∧ VarietyProperties k ∧ IdealSheafProperties k ∧ ValuativePointProperties k :=
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hG := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms k hB
  have hV := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties k hB hG
  have hC := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hB
  ⟨hB, hV, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties hB hG hV, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) hC⟩

theorem chartAxioms_and_properties_of_hasWittBaseOver {p : ℕ} [Fact p.Prime] {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ} (h : HasWittBaseOver p red t) : ChartAxioms Λ ∧ VarietyProperties Λ ∧ IdealSheafProperties Λ ∧ ValuativePointProperties Λ := by
  obtain ⟨e, s, φ, hB⟩ := h
  haveI := hB.noeth
  exact chartAxioms_and_properties_of_isNoetherianRing Λ

theorem exists_liesOver_of_corresponds {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
    {Λ kb K Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field kb] [Field Kb] [Algebra kb Kb] {m : ℕ}
    {t : Fin m → Λ} {jj : ℕ} (T : CompletionTiltPair Vp Λ K kb Kb t jj) {P : UntiltPoint Vp Λ K t} {τ : TiltPoint Vp kb Kb}
    (h : T.Corresponds P τ) : ∃ wb : LocalSeminorm kb Kb, τ.LiesOver wb := by
  obtain ⟨D, -, jl, τc, -, htilt, -⟩ := h
  obtain ⟨hmem, -, hη⟩ := htilt
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp τ fun c => ?_
  let x : D.Rb := ⟨algebraMap kb Kb c, D.Rb.algebraMap_mem c⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb x)
  unfold TiltPoint.seminorm
  rw [dif_pos (hmem x)]
  have e := hη x s hs
  simp only [x] at e
  rw [e, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap]
  exact_mod_cast Vp.le_one _

end LiftedIdealNormBounds

namespace TiltIdealCorrespondence
theorem existsMatchedTiltIdealOfStable_of_polynomialBound (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] (hExistsDescendedIdealNormPow : LiftedIdealNormBounds.ExistsDescendedIdealNormPow p Λ kb) (hH2 : LiftedIdealNormBounds.ExistsRadiusElementBoundingPowers p Λ kb) (hPoly : LiftedIdealNormBounds.PolynomialBoundAtEveryBase p Λ kb) :
    ExistsMatchedTiltIdealOfStable p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I hTS
  obtain ⟨hB, hVar, hIΛ, hPt⟩ := LiftedIdealNormBounds.chartAxioms_and_properties_of_hasWittBaseOver hstd.1
  exact existsMatchedTiltIdealOfStable_of_chartAxioms p Λ kb hB hVar hIΛ hPt hExistsDescendedIdealNormPow hH2 hPoly O Vp red t KV F eqv V Tv r₀ om hstd yy I hTS
end TiltIdealCorrespondence

namespace LiftedIdealNormBounds
theorem extendedIdealNormEqRestriction (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    [Desingularization.LogResolution.FFiniteCharPos kb] : ExtendedIdealNormEqRestriction p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J hJ P' P τ hP hr hcorr
  obtain ⟨hB, hVar, hIΛ, -⟩ := chartAxioms_and_properties_of_hasWittBaseOver hstd.1
  exact extendedIdealNormEqRestriction_of_chartAxioms p Λ kb hB hVar hIΛ O Vp red t KV F eqv V Tv r₀ om omD hstd yy J hJ P' P τ hP hr hcorr
end LiftedIdealNormBounds

namespace TiltSupremumLiftsOfMoveRefinement
theorem existsTiltIdealNormEqPow_of_descendedIdealNormPow
    (hExistsDescendedIdealNormPow : ∀ (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb],
      LiftedIdealNormBounds.ExistsDescendedIdealNormPow p Λ kb) : ExistsTiltIdealNormEqPowOfBallConstant.{u} :=
  existsTiltIdealNormEqPow_of_extendedIdealNorm hExistsDescendedIdealNormPow (fun p _ Λ kb _ _ _ _ _ => LiftedIdealNormBounds.extendedIdealNormEqRestriction p Λ kb)
end TiltSupremumLiftsOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
