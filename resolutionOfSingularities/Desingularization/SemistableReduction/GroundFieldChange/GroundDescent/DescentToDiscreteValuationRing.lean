import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.ReductionFromLogCharts
import Desingularization.SemistableReduction.GroundFieldChange.GroundDescent.GroundDescent

open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def ExistsLevelOfSmoothGenericFiber : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupWithLogCharts g →
    ∀ (X₀ : Scheme.{u}) (f : X₀ ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) →
      ∃ L₀ : DiscreteSubfieldOverFracField g, ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
        (j : O' →+* g.Eb), IsValuationRingOfDiscreteSubfield g ι L₀ O' j → ComponentwiseSemistableBlowup O' f

theorem chartComposition_of_setup (h1 : ExistsDictionaryOfSmoothGenericFiber.{u}) (hB : ForallFunctionFieldBaseLevels.{u}) (h2 : IntegralSemistableBlowupOfLogCharts.{u}) : ExistsLevelOfSmoothGenericFiber.{u} := by
  intro kk _ _ _ O _ _ _ g _ ι hg hR hK X₀ f _ _ _ _ hsm
  obtain ⟨h, K, iF, iA, X, F₁, hF, hV, hG, hD⟩ := h1 kk O g ι hg hR X₀ f hsm
  obtain ⟨L₀, F, 𝔰, N, hle, hlev, h3, hN, hnv, hSS, hch⟩ := hK h K X hF hV hG F₁
  refine ⟨L₀, fun O' _ _ _ _ j hj => ?_⟩
  obtain ⟨hno, q, hint, M, κ, hq, -, hfn, ⟨ϖ', hϖ, hϖi⟩, hmeet, hnor, hpts⟩ := hD L₀ F hle hlev O' j hj
  have hne : ∀ i, (F i).uniformizerForm ≠ 0 := fun i =>
    (map_ne_zero (algebraMap (F i).E (F i).FormField)).2 fun h0 => (F i).ne (congrArg Subtype.val h0)
  have key := fun i => h2 (F i).E (F i).valuation O' (κ i) (q i).subscheme ((q i).subschemeι ≫
      Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O')))) (F i).FormField (M i) (F i).uniformizerForm ((F i).formSpace (X i)) (𝔰 i) N
      ((⨅ (l : Fin h) (_ : l ≠ i), q l).comap (q i).subschemeι) (hB kk g hR (K i) (hF i) (F i)) (hfn i) (h3 i).2.1 (h3 i).2.2 (hN i) (hnv i) (hSS i)
      (hpts i) ⟨ϖ', hϖ, hϖi i⟩ (hne i) (hnor i) (hmeet i) rfl rfl (hch i)
  choose b W π hb1 hb2 hb3 hb4 hb5 using key
  exact ⟨hno, h, q, b, W, π, hq, hb1, hb2, hb3, hb4, hb5⟩

def SemistableReductionOfGround : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk]
    (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : RankOneBase kk) [CharZero g.Eb] (ι : O →+* g.Eb),
    IsRankOneBaseFor O g ι → Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupWithLogCharts g → SemistableReductionEtaleLocallyStandard O

theorem chart_compatible_of_dvr_of_gluing (h1 : DiscreteSubfieldRingIsLocalizationOfIntegralClosure.{u}) (h2 : ExistsLevelOfSmoothGenericFiber.{u}) (h3 : ComponentwiseSemistableImpliesSemistableBlowup.{u}) : SemistableReductionOfGround.{u} := by
  intro kk _ _ _ O _ _ _ g _ ι hg hR hK X₀ f _ _ _ _ hsm
  obtain ⟨L₀, hL⟩ := h2 kk O g ι hg hR hK X₀ f hsm
  obtain ⟨E', i1, i2, i3, i4, i5, M, i6, i7, j, hj⟩ := h1 kk O g ι hg L₀
  exact ⟨E', i1, i2, i3, i4, i5, M, i6, i7, h3 O (Localization.AtPrime M) X₀ f (hL (Localization.AtPrime M) j hj)⟩

theorem chart_compatible_of_dvr_of_stalk_of_chart (hB1 : DiscreteSubfieldRingIsLocalizationOfIntegralClosure.{u}) (hS : ExistsDictionaryOfSmoothGenericFiber.{u}) (hB : ForallFunctionFieldBaseLevels.{u}) (hN : NormalizationIsFinite.{u}) (hC : ExistsIdealSheafOfCoherentIdeal.{u}) (hO : ExistsIdealBlowupEqNormalizedBlowup.{u})
    (hSt : IsStrictSemistableOfRegularSemistableStalks.{u}) (hF : BaseFunctionEqOfCompatible.{u}) (p1 : LogChartEtaleOverStandardModel.{u}) (p2 : ExistsEtaleOpenOfEtaleOverStandardModel.{u}) (p3 : ComponentwiseSemistableImpliesSemistableBlowup.{u}) : SemistableReductionOfGround.{u} :=
  chart_compatible_of_dvr_of_gluing hB1 (chartComposition_of_setup hS hB (integralSemistableBlowupOfLogCharts_of_etaleStandardModel hN hC hO hSt hF p1 p2)) p3

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
