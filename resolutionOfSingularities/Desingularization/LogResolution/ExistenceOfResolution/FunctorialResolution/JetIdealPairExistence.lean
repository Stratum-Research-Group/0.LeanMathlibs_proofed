import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GluingFromUntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.AdaptedImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.FunctionNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.IntegrallyClosedLocalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.MovesThroughChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.SpecialBoundaryPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.ColoredStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairExistence
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jet_ideal_pair_exists_unique (p : ℕ) [Fact p.Prime] (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p) (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LocalJetInvariantIdealsExist.{u} p)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdaptedStrictChart.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairExistsUnique.{u} p := by
  intro E N h hN hhN s X ρ hO
  have hπ : X.π = E.boundaryIdeal.comap ρ := hO.2.1
  have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IntegrallyClosedIdealEqOfUntiltNormEq.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.integrally_closed_ideal_eq_of_untilt_norm_eq_of_strict_charts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.exists_strict_chart_of_strict_charts p hS)
  refine ⟨?_, ?_⟩
  · have hloc := fun z : {z // z ∈ (X.π.support : Set X.V)} => hH E N h hN hhN s X ρ hO z.1 z.2
    choose U Ja Jb hzU HJ using hloc
    have hch := fun z : {z // z ∈ (X.π.support : Set X.V)} =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.exists_strict_chart_with_colors p hS s X (U z).1 z.1 (hzU z) z.2
    choose χ L γ hsL hoi hzr hrU using hch
    have hka := fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_integrallyClosed_local_ideal (χ z) (hsL z).2.2.1 X.π (Ja z) (hsL z).2.2.2.2.1 (h + 1) (Nat.succ_pos _)
    choose Ka' hKai hKas hKan using hka
    have hkb := fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_integrallyClosed_local_ideal (χ z) (hsL z).2.2.1 X.π (Jb z) (hsL z).2.2.2.2.1 (N + h + 1) (Nat.succ_pos _)
    choose Kb' hKbi hKbs hKbn using hkb
    have key : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp → ∀ z (j : (χ z).S →+* WittVector p O) (χa : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p) (ja : χa.S →+* WittVector p O),
        χa.IsStrictForRootedSetup E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (χ z) j → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χa ja → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χa ja E.boundaryFunction → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ (χ z) j χa ja →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ z).asChartOfDomain j (Ka' z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χa ja E.I E.boundaryFunction N h (E.c - 1) ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (χ z).asChartOfDomain j (Kb' z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant Vp χa ja E.I E.boundaryFunction N h (E.c - 1) := by
      intro O _ _ _ Vp hAC hSF z j χa ja hsa hj hja hTa hI
      have hrange : ∀ w, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint (χ z) j).base w ∈ (U z).1 := fun w => by
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltPoint_eq]
        exact hrU z ⟨_, rfl⟩
      obtain ⟨h1, h2⟩ := HJ z O Vp hAC hSF (χ z) j χa ja hsa hj hja hTa hI hrange
      have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_monomial_eq_of_isImage ρ E.boundaryIdeal X.π hπ Vp (χ z) j (hsL z).2.2.2.2.1 χa ja hsa.1 hI
      have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j ((χ z).C.equation p)) (j (∏ i, (χ z).C.coord i ^ (χ z).C.α i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χa ja E.boundaryFunction :=
        hx ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.untiltNorm_monomial_le_functionNorm Vp E χa hsa ja
      have hG1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χa ja E.boundaryFunction ^ (h + 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.firstJetInvariant Vp χa ja E.I E.boundaryFunction N h (E.c - 1) :=
        le_max_right _ _
      have hG2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χa ja E.boundaryFunction ^ (N + h + 1) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.secondJetInvariant Vp χa ja E.I E.boundaryFunction N h (E.c - 1) := by
        refine le_trans ?_ (le_max_right _ _)
        rw [show N + h + 1 = N + (h + 1) by omega, pow_add]
        exact mul_le_mul_of_nonneg_left hG1 zero_le
      constructor
      · rw [hKan z O Vp j hj.2, h1]
        exact max_eq_left (by exact_mod_cast (pow_le_pow_left₀ zero_le hle _).trans hG1)
      · rw [hKbn z O Vp j hj.2, h2]
        exact max_eq_left (by exact_mod_cast (pow_le_pow_left₀ zero_le hle _).trans hG2)
    have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.GlueIntegrallyClosedIdealsOnCharts.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.glue_integrally_closed_ideals_of_untilt_norm hV
    obtain ⟨Ka, hKa1, hKa2, hKa3⟩ := hG X.V X.str X.π X.B X.crs χ Ka'
      (fun z => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL (hsL z), hoi z, hzr z, hKai z, hKas z⟩) (by
        intro O _ _ _ Vp hAC hSF z₁ z₂ j₁ j₂ hj₁ hj₂ hSame
        obtain ⟨χa, ja, hsa, hja, hTa, hI₁⟩ :=
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_adapted_image_point hS hA E ρ X.π hπ X.B Vp hAC hSF (χ z₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL (hsL z₁)) j₁ hj₁
        have hI₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.isImage_of_sameUntiltPoint_left hSame hI₁
        rw [(key O Vp hAC hSF z₁ j₁ χa ja hsa hj₁ hja hTa hI₁).1,
          (key O Vp hAC hSF z₂ j₂ χa ja hsa hj₂ hja hTa hI₂).1])
    obtain ⟨Kb, hKb1, hKb2, hKb3⟩ := hG X.V X.str X.π X.B X.crs χ Kb'
      (fun z => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL (hsL z), hoi z, hzr z, hKbi z, hKbs z⟩) (by
        intro O _ _ _ Vp hAC hSF z₁ z₂ j₁ j₂ hj₁ hj₂ hSame
        obtain ⟨χa, ja, hsa, hja, hTa, hI₁⟩ :=
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_adapted_image_point hS hA E ρ X.π hπ X.B Vp hAC hSF (χ z₁) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.isStrict_of_isStrictL (hsL z₁)) j₁ hj₁
        have hI₂ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.isImage_of_sameUntiltPoint_left hSame hI₁
        rw [(key O Vp hAC hSF z₁ j₁ χa ja hsa hj₁ hja hTa hI₁).2,
          (key O Vp hAC hSF z₂ j₂ χa ja hsa hj₂ hja hTa hI₂).2])
    refine ⟨Ka, Kb, hKa1, hKb1, hKa2, hKb2, ?_⟩
    intro O _ _ _ Vp hAC hSF χ' j' χa ja hsa hj' hja hTa hI
    obtain ⟨x, -, hxZ, hmove⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_special_point_in_boundary Vp hAC hSF ρ E.boundaryIdeal X.π hπ χ' j' hj' χa ja hja hsa.1 hI
    let z : {z // z ∈ (X.π.support : Set X.V)} := ⟨_, hxZ⟩
    haveI := hoi z
    obtain ⟨j₀, hCh₀, hSame, hI₀⟩ := hmove (χ z) (hzr z) (hsL z).2.2.2.2.1
    have e1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V Ka O Vp (χ z) χ' j₀ j' hCh₀ hj' hSame
    have e2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ideal_norm_chart_independent p X.V Kb O Vp (χ z) χ' j₀ j' hCh₀ hj' hSame
    obtain ⟨k1, k2⟩ := key O Vp hAC hSF z j₀ χa ja hsa hCh₀ hja hTa hI₀
    exact ⟨by rw [← e1, hKa3 O Vp hAC hSF z j₀ hCh₀, k1], by rw [← e2, hKb3 O Vp hAC hSF z j₀ hCh₀, k2]⟩
  · intro Ka Kb Ka' Kb' H H'
    have hn : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp → ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (j : χ.S →+* WittVector p O), χ.IsStrict X.π X.B → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j Ka = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j Ka' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j Kb = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j Kb' := by
      intro O _ _ _ Vp hAC hSF χ j hs hj
      obtain ⟨χa, ja, hsa, hja, hTa, hI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_adapted_image_point hS hA E ρ X.π hπ X.B Vp hAC hSF χ hs j hj
      have k := H.2.2.2.2 O Vp hAC hSF χ j χa ja hsa hj hja hTa hI
      have k' := H'.2.2.2.2 O Vp hAC hSF χ j χa ja hsa hj hja hTa hI
      exact ⟨k.1.trans k'.1.symm, k.2.trans k'.2.symm⟩
    exact ⟨hV X.V X.str X.π X.B X.crs Ka Ka' H.1 H'.1 H.2.2.1 H'.2.2.1
        fun O _ _ _ Vp hAC hSF χ j hs hj => (hn O Vp hAC hSF χ j hs hj).1,
      hV X.V X.str X.π X.B X.crs Kb Kb' H.2.1 H'.2.1 H.2.2.2.1 H'.2.2.2.1
        fun O _ _ _ Vp hAC hSF χ j hs hj => (hn O Vp hAC hSF χ j hs hj).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPairExistence
