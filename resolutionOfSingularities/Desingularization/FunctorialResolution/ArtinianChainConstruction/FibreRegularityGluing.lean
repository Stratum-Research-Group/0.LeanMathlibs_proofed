import Desingularization.FunctorialResolution.ArtinianChainConstruction.GeneratorConditions
import Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.TubeChartLocalization
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.FormalRegularityByGluing
import Desingularization.FunctorialResolution.ChainConstruction.NormBounds
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBounds
import Desingularization.FunctorialResolution.ChainConstruction.ValuativeChartConditions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularityGluing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra
attribute [local instance 5000] _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.distribMulActionSubalgebra _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.algebraSubalgebraAway

private lemma charts_regular_of_local (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcsLocalizeToTubeCharts.{u}) (hFF : _root_.Desingularization.FunctorialResolution.ArcsLiftToCharts.{u}) {k : Type u} [Field k] [PerfectField k] [_root_.Desingularization.PerfectBaseField k]
    (p : ℕ) [Fact p.Prime] [CharP k p] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (hft : Algebra.FiniteType k A) (hred : IsReduced A) {𝔈 : Submodule A K} {IS : Ideal A} {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ}
    [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ}
    {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)} {ι Λ : Type} [Fintype ι] [Fintype Λ] {Ach : ι → Subalgebra k S.AmbientFunctionField}
    {ci cj : Λ → ι} {hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ}
    (hP : _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d) (s : Finset ℕ) (e : ℕ → K) (hR : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum Q 𝔈 IS)
    (hE : Submodule.span A {x | x ∈ 𝔈 ∧ IsUnit x} = 𝔈)
    (hEI : Submodule.span A {x | x ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS ∧ IsUnit x} = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hD : _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e)
    {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (j₀ : Q.Chart h₁ h₂)
    (hj₀ : j₀ ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) [Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀)]
    (hkR : ∀ c0 : k, algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀) c0 =
      (algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀)).comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))
        (algebraMap A Q.bigradedAlgebra (algebraMap k A c0))) :
    ∀ 𝔭 : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀), 𝔭.IsPrime →
      algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀) (Q.chartParameter h₁ h₂) ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ)
        (u : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀) (u₁ : A₁) (Φ : Localization.Away u ≃+* Localization.Away u₁),
        u ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.ChainConstruction.IsValuativeChart (algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀) (Q.chartParameter h₁ h₂))
          (_root_.Desingularization.FunctorialResolution.ChainConstruction.NormBound S Ach J d ((algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀)).comp
            (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)))
            (algebraMap (Q.Chart h₁ h₂) (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q h₁ h₂ s e) j₀) (Q.chartParameter h₁ h₂))) t₁ JS N u u₁ Φ := by
  intro 𝔭 h𝔭 hT𝔭
  obtain ⟨i, j, a', b', hi, hj, w₁, w₂, g', Jm, hg', u, u₁, Φ, hu𝔭, hΦS, hΦT⟩ :=
    hL k p A K hft hred 𝔈 IS Q q m S T6 s e hR hE hEI hD n n' m₁ m₂ h₁ h₂ j₀ hj₀ 𝔭 h𝔭 hT𝔭
  exact _root_.Desingularization.FunctorialResolution.ChainConstruction.tube_chart_conditions hFF hP _ _ hkR (fun κ _ η => _root_.Desingularization.FunctorialResolution.ChainConstruction.exists_formalPoint_of_chart_map Q h₁ h₂ κ η) 𝔭 i j a' b' hi hj w₁ w₂ g' Jm hg' u u₁ Φ hu𝔭 hΦS hΦT

theorem _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fibre_regularity_of_local_and_gluing (hL : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcsLocalizeToTubeCharts.{u}) (hV : _root_.Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundGluing.{u}) : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ArcsRegularOverCharts.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hE hEI hD hFF hP mc cc
    hspan hunit c c' hc hc' _ _ _ ρ _ g hg
  let _ : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  intro toR Tch
  have hco := hP.2.2.2.2.1
  have hCoh := hP.2.2.2.2.2.2.2.2.2.2 hco
  have hkR : ∀ c0 : k, algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) c0 =
      toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c0)) := fun c0 =>
    congrArg (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))) (_root_.Desingularization.FunctorialResolution.ChainConstruction.algebraMap_chart_base_field_eq Q hc hc' c0)
  have hcharts := charts_regular_of_local hL hFF p hft hred hP s e hR hE hEI hD hc hc' (ρ g) hg hkR
  obtain ⟨hN, hFn⟩ := hV k _ Tch (_root_.Desingularization.FunctorialResolution.ChainConstruction.NormBound S Ach J d toR Tch) (_root_.Desingularization.FunctorialResolution.ChainConstruction.normBound_unique S Ach J d hco hCoh toR Tch) hcharts
  rw [_root_.Desingularization.FunctorialResolution.ChainConstruction.psiIdeal_eq_boundedValuationSet]
  refine ⟨hN, fun κ _ _ hκ η h0 h1 P hPe => ?_⟩
  obtain ⟨r, ⟨P', hPe', i₀, y, hy, rfl⟩, hr⟩ := hFn κ hκ η h0 h1
  have hPP : P' = P := _root_.Desingularization.FunctorialResolution.ChainConstruction.formalPoint_ext P' P (RingHom.ext fun x => by rw [hPe, hPe'])
  subst hPP
  exact ⟨i₀, y, hy, hr⟩

end

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularityGluing
