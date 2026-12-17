import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.AffineValuationTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.ChartValuativeCriterion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IntegralEquations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ImagePointConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ValuationIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.ValuativeIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.PowerBound
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.pow_le_of_untiltIdealNorm_le (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.StrictChartsCoverBoundary.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (K : X.V.IdealSheafData)
    (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsIntegrallyClosedIdealSheaf K) (hKs : (K.support : Set X.V) ⊆ X.π.support) (k : ℕ)
    (H : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp →
      ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j : χ.S →+* WittVector p O), χ.IsStrict X.π X.B → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j X.π ^ k ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j K) :
    ∀ U : X.V.affineOpens, X.π.ideal U ^ k ≤ K.ideal U := by
  intro U f hf
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have := IsLocallyNoetherian.component_noetherian (X := X.V) U
  by_contra hn
  have hnot : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.IsIntegralOverIdeal (K.ideal U) f := fun h => hn (hK U f h)
  obtain ⟨w, h1, hsupp, c, hc, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_valuation_of_not_integralOver (K.ideal U) f hnot
  let P : PrimeSpectrum Γ(X.V, U) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal w h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.valuationLtOneIdeal_isPrime w h1⟩
  by_cases hZ : X.π.ideal U ≤ P.asIdeal
  · have hx := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U P X.π).2 hZ
    obtain ⟨χ, hχ, hxχ⟩ := hS X.V X.str X.π X.B X.crs _ hx
    obtain ⟨O, _, _, _, Vp, hAC, hF1, j, hj, hN⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_untilt_point_of_rank_one_point X.V X.str X.π X.B X.crs χ hχ U w ⟨h1, hsupp⟩ P (fun a => Iff.rfl) hZ hxχ
    have hH := H O Vp hAC hF1 χ j hχ hj
    rw [hN, hN] at hH
    have ha0 : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w X.π :=
      le_trans (by simp) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.le_idealSupNorm U h1 (X.π.ideal U).zero_mem)
    have hb : ∀ b ∈ X.π.ideal U, w b ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w X.π).toNNReal := fun b hb =>
      (Real.le_toNNReal_iff_coe_le ha0).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.le_idealSupNorm U h1 hb)
    have hf' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.valuation_le_pow_of_mem_pow w h1 _ _ hb k f hf
    have hf'' : (w f : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w X.π ^ k := by
      have := NNReal.coe_le_coe.2 hf'
      rwa [NNReal.coe_pow, Real.coe_toNNReal _ ha0] at this
    have hKc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.idealSupNorm U w K ≤ c :=
      csSup_le ⟨_, 0, (K.ideal U).zero_mem, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; exact_mod_cast hI a ha)
    have hc' : (c : ℝ) < w f := by exact_mod_cast hc
    linarith
  · have hx : U.2.fromSpec.base P ∉ (K.support : Set X.V) := fun h =>
      hZ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le U P X.π).1 (hKs h))
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.fromSpec_mem_support_iff_ideal_le] at hx
    obtain ⟨g, hg, hgP⟩ := SetLike.not_le_iff_exists.1 hx
    have hg1 : w g = 1 := le_antisymm (h1 g) (not_lt.1 hgP)
    have h2 := hI g hg
    rw [hg1] at h2
    exact absurd hc (not_lt.2 ((h1 f).trans h2))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.jet_ideal_pair_bound (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hIA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.ExistsAdaptedImageUntiltPoint.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairBound.{u} p := by
  intro E N h _ _ s X ρ hU Ka Kb hK U
  have hS' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_strict_chart_of_strict_charts p hS
  have key : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp → ∀ (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j' : χ'.S →+* WittVector p O), χ'.IsStrict X.π X.B → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j' →
      ∃ t : ℝ, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' X.π ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' X.π ≤ t ∧ t ^ (h + 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' Ka ∧
        t ^ (N + h + 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ' j' Kb := by
    intro O _ _ _ Vp hAC hF1 χ' j' hχ' hj'
    obtain ⟨χ, j, hst, hj, hA, hIm⟩ := hIA E N s X ρ hU O Vp hAC hF1 χ' j' hχ' hj'
    obtain ⟨hKa, hKb⟩ := hK.2.2.2.2 O Vp hAC hF1 χ' j' χ j hst hj' hj hA hIm
    obtain ⟨Tl, hT, -⟩ := hA
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_nonneg Vp χ' j' X.π, ?_, ?_, ?_⟩
    · rw [hU.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltIdealNorm_comap Vp ρ _ χ' j' χ j hIm]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltIdealNorm_span_le Vp χ j E.boundaryFunction hT).trans (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.untiltNorm_lift_le_functionNorm Vp χ j E.boundaryFunction hT)
    · rw [hKa]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant
      exact_mod_cast le_max_right _ _
    · rw [hKb]
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant
      have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N + h + 1) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ N * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (h + 1) := by
        rw [← pow_add, Nat.add_assoc]
      have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (N + h + 1) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.borderedJetMinorNorm Vp χ j E.I E.boundaryFunction N (E.c - 1))
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ N * max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.jetMinorNorm Vp χ j E.I E.boundaryFunction N (E.c - 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j E.boundaryFunction ^ (h + 1))) := by
        rw [e]
        exact le_max_of_le_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      exact_mod_cast hle
  have ha := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.pow_le_of_untiltIdealNorm_le hS' X Ka hK.1 hK.2.2.1 (h + 1) (fun O _ _ _ Vp hAC hF1 χ' j' hχ' hj' => by
    obtain ⟨t, h0, ht, h1, -⟩ := key O Vp hAC hF1 χ' j' hχ' hj'
    exact (pow_le_pow_left₀ h0 ht _).trans h1) U
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.pow_le_of_untiltIdealNorm_le hS' X Kb hK.2.1 hK.2.2.2.1 (N + h + 1) (fun O _ _ _ Vp hAC hF1 χ' j' hχ' hj' => by
    obtain ⟨t, h0, ht, -, h2⟩ := key O Vp hAC hF1 χ' j' hχ' hj'
    exact (pow_le_pow_left₀ h0 ht _).trans h2) U
  rw [show N + 2 * h + 2 = (h + 1) + (N + h + 1) by ring, pow_add]
  exact Ideal.mul_mono ha hb

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairBound.PowerBound
