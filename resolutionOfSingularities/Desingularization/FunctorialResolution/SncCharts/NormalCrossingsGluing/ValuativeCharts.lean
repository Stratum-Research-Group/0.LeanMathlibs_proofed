import Desingularization.FunctorialResolution.ChainConstruction.GoodChainsFromChartRegularity
import Desingularization.FunctorialResolution.ChainConstruction.HeightBoundOfCover
import Desingularization.FunctorialResolution.ChainConstruction.ValuativeChartConditions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.ValuativeCharts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalizedBlowupRegularOver_of_normalCrossings {S : Type u} [CommRing S] {J : Ideal S} {t : S} (h : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup J t) :
    _root_.Desingularization.FunctorialResolution.NormalizedBlowupRegularOver J t := fun j hj Q hQ => _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isRegularLocalRing_of_isSimpleNormalCrossing (h j hj Q hQ)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.isValuativeChart_of_normalCrossings {k R : Type u} [Field k] [CommRing R] [Algebra k R] {t : R}
    {Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) → ℝ → Prop} {A₁ : Type u} [CommRing A₁]
    [Algebra k A₁] {t₁ : A₁} {JS : Ideal A₁} {N : ℕ} {u : R} {u₁ : A₁}
    {Φ : Localization.Away u ≃+* Localization.Away u₁} (h : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IsNormalCrossingsValuativeChart t Bd t₁ JS N u u₁ Φ) :
    _root_.Desingularization.FunctorialResolution.ChainConstruction.IsValuativeChart t Bd t₁ JS N u u₁ Φ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalizedBlowupRegularOver_of_normalCrossings h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.valuativeGluing_of_integralClosure_localGluing (h2 : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsIntegralClosure.{u}) (h3 : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsLocalGluing.{u}) : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.ValuativeGluingOfNormalCrossings.{u} := by
  intro k R _ _ _ t Bd huniq hcharts
  have hchartsR : ∀ 𝔭 : Ideal R, 𝔭.IsPrime → t ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
        (Φ : Localization.Away u ≃+* Localization.Away u₁), u ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.ChainConstruction.IsValuativeChart t Bd t₁ JS N u u₁ Φ := by
    intro 𝔭 hp ht
    obtain ⟨A₁, i1, i2, t₁, JS, N, u, u₁, Φ, hu, hC⟩ := hcharts 𝔭 hp ht
    exact ⟨A₁, i1, i2, t₁, JS, N, u, u₁, Φ, hu, _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.isValuativeChart_of_normalCrossings hC⟩
  refine ⟨h3 R t _ fun 𝔭 hp ht => ?_, fun κ _ _ hκ η h0 h1' => ?_⟩
  · obtain ⟨A₁, i1, i2, t₁, JS, N, u, u₁, Φ, hu, hC⟩ := hcharts 𝔭 hp ht
    letI := i1; letI := i2
    exact ⟨A₁, i1, t₁, u, u₁, Φ, _, hu, hC.2.2.2.2.2.1,
      _root_.Desingularization.FunctorialResolution.ChainConstruction.valuationIdealIsIntegralClosureOnCharts k R t Bd huniq hchartsR A₁ t₁ JS N u u₁ Φ (_root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.isValuativeChart_of_normalCrossings hC),
      h2 A₁ t₁ JS N u₁ hC.1 hC.2.1 hC.2.2.2.1 hC.2.2.2.2.2.2.1 hC.2.2.2.2.2.2.2.1⟩
  · exact (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuative_bound_gluing k R t Bd huniq hchartsR).2 κ hκ η h0 h1'

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.ValuativeCharts
