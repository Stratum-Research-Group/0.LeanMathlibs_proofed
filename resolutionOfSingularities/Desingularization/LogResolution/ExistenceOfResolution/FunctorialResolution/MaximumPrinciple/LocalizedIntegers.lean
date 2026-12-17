import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.NormConstancyOnBalls
import Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.DominatingValuationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.BallPointCorrespondence
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HypothesesOverIntLocalizations.ChartAndModelHypotheses
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.OpenMoveValuation
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesAndPolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.LocalizedIntegers

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.maximum_principle_of_ball_move_of_positive_norm (k : Type u) [CommRing k] (hMB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMovesEqUnitBallPoints k) (hNP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsPosNormOfCenter k) (hGG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.NormConstantOnPositiveBalls.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariantUnderCentreMoves k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hAC hCy F₀ N? l X' hp hb J P R hJ hPt hR hcR hall Q hQ
  classical
  obtain ⟨R₁, hR₁X, j, hjJ, hj0, A, hA, ⟨𝔭, h𝔭, rfl⟩, hdom⟩ := hR
  have hdown : ∀ Q' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q' R₁ := fun Q' hc =>
    ⟨le_trans hdom.1 hc.1, fun f hf => ⟨(hc.2 f (hdom.1 hf)).1,
      fun hlt hu => (hc.2 f (hdom.1 hf)).2.mp hlt ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩,
      fun hnu => (hc.2 f (hdom.1 hf)).2.mpr (hdom.2 ⟨hf, hnu⟩).2⟩⟩
  have hIsub : J R₁ ⊆ R₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.apply_subset_of_isCoherentIdeal X'.F.var hJ.1 hR₁X
  have hjR₁ : j ∈ R₁ := hIsub hjJ
  have hdivA : ∀ g ∈ J R₁, g / j ∈ A := fun g hg => by
    rw [hA]
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin k ((R₁ : Set K') ∪ (fun f => f / j) '' J R₁))
      (x := ⟨g / j, Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)⟩))
  have hAR : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle : ∀ Q' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭) → ∀ g ∈ J R₁, Q'.seminorm g ≤ Q'.seminorm j := fun Q' hc g hg => by
    have h1 := hc.2 (g / j) (hAR (hdivA g hg))
    have e : g = g / j * j := (div_mul_cancel₀ g hj0).symm
    rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_mul hCy Q' (hc.1 (hAR (hdivA g hg))) ((hdown Q' hc).1 hjR₁)]
    exact mul_le_of_le_one_left (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveNorms.valuation_nonneg Q' j) h1.1
  have hpos : ∀ Q' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K', Q' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭) → 0 < Q'.seminorm j := by
    intro Q' hQt hc
    obtain ⟨w, hwR, hwv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k K' p O V hCy Q'
    have hwc : ∀ R', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q' R' → w.IsCentredAt R' := fun R' hc' =>
      ⟨by rw [hwR]; exact hc'.1, fun f hf => by rw [hwv]; exact hc'.2 f hf⟩
    have hwt : w ∈ X'.F.tube X'.F.X :=
      ⟨by rw [hwR]; exact hQt.1, by rw [hwR]; exact hQt.2.1, R₁, hR₁X, hwc R₁ (hdown Q' hc)⟩
    obtain ⟨f₁, hf₁J, hf₁pos⟩ := hNP K' l X'.F J hJ w hwt R₁ hR₁X (hwc R₁ (hdown Q' hc))
    by_contra hn
    have h2 := le_trans (hle Q' hc f₁ hf₁J) (not_lt.1 hn)
    rw [← hwv] at h2
    linarith
  have hun : ∀ Q' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭) → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X J Q' = Q'.seminorm j := by
    intro Q' hc
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm
    apply IsGreatest.csSup_eq
    refine ⟨⟨R₁, hR₁X, hdown Q' hc, j, hjJ, rfl⟩, ?_⟩
    rintro t ⟨R', hR', hcR', f, hf, rfl⟩
    have e : R' = R₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint.isCenter_unique hCy X'.F.var Q' hR' hR₁X hcR' (hdown Q' hc)
    subst e
    exact hle Q' hc f hf
  obtain ⟨n, π₀, h, ι, hπ, ⟨ψ₀, hψ₀, hcP⟩, hmv, hball⟩ :=
    hMB hloc K K' p O V hAC hCy F₀ N? l X' hp hb P R₁ hPt hR₁X (hdown P hcR)
  obtain ⟨γ, hγ⟩ := Ideal.Quotient.mk_surjective (ι ⟨j, hjR₁⟩)
  have hval : ∀ (Q' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint R₁ ι Q' ψ → Q'.seminorm j = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ γ) := fun Q' ψ hc =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm.seminorm_eq_untiltNorm_of_eval_eq hCy (hc.2.1 hjR₁) (hc.2.2 ⟨j, hjR₁⟩ γ hγ (hc.2.1 hjR₁)) hc.1
  have hzf : ∀ (ε : Fin n → O) ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h)) (ψ γ) := by
    intro ε ψ hψ
    obtain ⟨Q', hQ'B, hc⟩ := hball ε ψ hψ
    have hp : 0 < Q'.seminorm j := by
      rcases hQ'B with e | hm
      · rw [e]; exact hpos P hPt hcR
      · exact hpos Q' hm.2.1 (hall Q' hm)
    rw [hval Q' ψ hc] at hp
    exact_mod_cast hp
  obtain ⟨ε, ψ, hψ, hQc⟩ := hmv Q hQ
  rw [hun Q (hall Q hQ), hun P hcR, hval Q ψ hQc, hval P ψ₀ hcP]
  exact congrArg _ (hGG p O V hAC n π₀ h γ hπ hzf ε ψ ψ₀ hψ hψ₀)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.maximum_principle_localized_integers (p : ℕ) [Fact p.Prime] (hGG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.NormConstantOnPositiveBalls.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CentreMoveNormInvariance.NormInvariantUnderCentreMoves (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.maximum_principle_of_ball_move_of_positive_norm (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.openMovesEqUnitBallPoints_of_existsAmbientToricChartAwayAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HypothesesOverIntLocalizations.existsAmbientToricChartAwayAt_of_intLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl p _⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.unramifiedPerfectResidueAtPrimes_intLocalizationAtPrime p)))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.HypothesesOverIntLocalizations.existsPosNormOfCenter_of_intLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.isLocalization_primeCompl p _⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.unramifiedPerfectResidueAtPrimes_intLocalizationAtPrime p))
    hGG

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MaximumPrinciple.LocalizedIntegers
