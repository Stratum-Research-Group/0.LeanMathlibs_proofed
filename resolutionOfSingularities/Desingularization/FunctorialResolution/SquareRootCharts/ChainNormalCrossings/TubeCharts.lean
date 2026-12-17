import Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularity.FibreRegularity
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FibreRegularityGluing
import Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.TubeChartLocalization
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.FormalRegularityByGluing
import Desingularization.FunctorialResolution.ChainConstruction.NormBounds
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBounds
import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.NormalCharts.FiniteTypeNormal
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.JetCoversAndArcLifts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.Definitions
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.TubeCharts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra
attribute [local instance 5000] _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.distribMulActionSubalgebra _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SubalgebraInstances.algebraSubalgebraAway

private lemma snc_transfer_along_tube_chart {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K}
    {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField)
    (d : ℕ) {R A₁ : Type u} [CommRing R] [Algebra k R] [CommRing A₁] [Algebra k A₁] (toR : Q.bigradedAlgebra →+* R) (Tch : R)
    (toA : Q.bigradedAlgebra →+* A₁) (T₁ : A₁) (u : R) (u₁ : A₁) (Φ : Localization.Away u ≃+* Localization.Away u₁)
    (hΦS : ∀ x, Φ (algebraMap R _ (toR x)) = algebraMap A₁ _ (toA x))
    (hΦT : Φ (algebraMap R _ Tch) = algebraMap A₁ _ T₁)
    (hkR : ∀ c : k, algebraMap k R c = toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c)))
    (hkA : ∀ c : k, algebraMap k A₁ c = toA (algebraMap A Q.bigradedAlgebra (algebraMap k A c)))
    (JS : Ideal A₁) (N : ℕ) (hJS : T₁ ^ N ∈ JS) (hNR : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JS T₁) (hN : IsNoetherianRing A₁)
    (hic : IsIntegrallyClosed A₁) (hft : Algebra.FiniteType k A₁) (hT₁ : T₁ ∈ nonZeroDivisors A₁)
    (hPt : ∀ (κ : Type u) [Field κ] (η : R →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), ∃ P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), P.eval = η.comp toR)
    (hfun : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η₁ : A₁ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
      0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η₁ T₁) → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η₁ T₁) < 1 → ∀ P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ s, P.eval s = η₁ (toA s)) →
        ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P (η₁ T₁) v) ∧
          _root_.Desingularization.FunctorialResolution.setNorm η₁ (JS : Set A₁) = _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) :
    _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IsNormalCrossingsValuativeChart Tch (_root_.Desingularization.FunctorialResolution.ChainConstruction.NormBound S Ach J d toR Tch) T₁ JS N u u₁ Φ := by
  refine ⟨hN, hic, hft, hT₁, fun c => ?_, hΦT, hJS, hNR, fun κ _ _ hκ η η₁ hu hη₁ h0 h1 => ?_⟩
  · rw [hkR, hΦS, hkA]
  · have hsymm : ∀ x, Φ.symm (algebraMap A₁ _ (toA x)) = algebraMap R _ (toR x) := fun x => by
      rw [← hΦS, RingEquiv.symm_apply_apply]
    have hev : ∀ x, η₁ (toA x) = η (toR x) := fun x => by
      rw [hη₁, hsymm]; exact IsLocalization.Away.lift_eq (x := u) hu (toR x)
    have hT1 : η₁ T₁ = η Tch := by
      rw [hη₁, ← hΦT, RingEquiv.symm_apply_apply]; exact IsLocalization.Away.lift_eq (x := u) hu Tch
    obtain ⟨P, hPe⟩ := hPt κ (η : R →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
    obtain ⟨i₀, y, hy, heq⟩ := hfun κ hκ η₁ (hT1 ▸ h0) (hT1 ▸ h1) P (fun s => by rw [hPe, hev]; rfl)
    exact ⟨_, ⟨P, fun x => by rw [hPe]; rfl, i₀, y, fun v hv => by rw [hy v hv, hT1], rfl⟩, heq⟩

private lemma tube_snc_chart (hFS : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsOfTubeChartBlowups.{u}) {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [Algebra k A]
    [CommRing K] [Algebra A K] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m}
    {T6 : S.TubeCover} {hρ : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.IsRepresentation S.ρ} {F : _root_.Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)} {ι Λ : Type} [Fintype ι] [Fintype Λ]
    {Ach : ι → Subalgebra k S.AmbientFunctionField} {ci cj : Λ → ι} {hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ} (hP : _root_.Desingularization.FunctorialResolution.JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d)
    (hYc : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartBlowupsHaveNormalCrossings S T6 Ach J k₀ d)
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R)
    (hkR : ∀ c : k, algebraMap k R c = toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c)))
    (hPt : ∀ (κ : Type u) [Field κ] (η : R →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), ∃ P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), P.eval = η.comp toR) (𝔭 : Ideal R)
    (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
    (w₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (w₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
    (g' : Fin (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.codim → S.TubeRing i j)
    (Jm : Fin (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.codim ↪ Fin (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.numCoords)
    (hg' : ∀ ι', g' ι' ∈ (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.vanishingIdeal S.tubeLevel) (u : R)
    (u₁ : (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (Φ : Localization.Away u ≃+* Localization.Away u₁)
    (hu𝔭 : u ∉ 𝔭)
    (hΦS : ∀ x : Q.bigradedAlgebra, Φ (algebraMap R (Localization.Away u) (toR x)) =
      algebraMap ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (Localization.Away u₁)
        (algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) x)))
    (hΦT : Φ (algebraMap R (Localization.Away u) Tch) =
      algebraMap ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (Localization.Away u₁)
        (algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter)) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
      (Φ : Localization.Away u ≃+* Localization.Away u₁), u ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IsNormalCrossingsValuativeChart Tch (_root_.Desingularization.FunctorialResolution.ChainConstruction.NormBound S Ach J d toR Tch) t₁ JS N u u₁ Φ := by
  letI iA : Algebra k ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) :=
    ((algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)).comp
      (algebraMap k (Q.Chart w₁ w₂))).toAlgebra
  have hY := hP.2.2.2.2.2.2.2.2.2.1 i j a' b' hi hj w₁ w₂ g' Jm hg'
  dsimp only at hY
  obtain ⟨JS, hJS, hfun⟩ := hY
  have hNR := hFS k A K Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP hYc i j a' b' hi hj w₁ w₂ g' Jm hg' JS hJS hfun
  have hCF := _root_.Desingularization.FunctorialResolution.FormalTubes.chartsFiniteTypeAndNormal k (Q.Chart w₁ w₂) (T6.chart i j a' b' hi hj w₁ w₂).fiberData (S.TubeRing i j)
    (T6.chart i j a' b' hi hj w₁ w₂).embeddingData 0 0 0 ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.jacobianDet g' Jm)
  have hft1 : Algebra.FiniteType k ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) := hCF.2.2.1
  have hunit : IsUnit (algebraMap (Q.Chart w₁ w₂)
      (Localization.Away ((T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter *
        (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.restriction ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.jacobianDet g' Jm)))
      (T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter) :=
    isUnit_of_mul_isUnit_left (by
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit ((T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter *
        (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.restriction ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.jacobianDet g' Jm)))
  have hT₁ : algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)
      (T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter ∈ nonZeroDivisors ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) :=
    ⟨fun x hx => Subtype.ext (hunit.mul_right_eq_zero.1 (congrArg Subtype.val hx)),
      fun x hx => Subtype.ext (hunit.mul_left_eq_zero.1 (congrArg Subtype.val hx))⟩
  have hkA : ∀ c0 : k, algebraMap k ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) c0 =
      ((algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)).comp
        (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂))) (algebraMap A Q.bigradedAlgebra (algebraMap k A c0)) := fun c0 =>
    congrArg (algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)) (_root_.Desingularization.FunctorialResolution.ChainConstruction.algebraMap_chart_base_field_eq Q w₁ w₂ c0)
  exact ⟨_, inferInstance, iA, _, JS, k₀ * d, u, u₁, Φ, hu𝔭,
    snc_transfer_along_tube_chart S Ach J d toR Tch _ _ u u₁ Φ hΦS hΦT hkR hkA JS (k₀ * d) hJS hNR
      (Algebra.FiniteType.isNoetherianRing k _) hCF.2.2.2 hft1 hT₁ hPt hfun⟩

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.arcs_snc_over_charts_of_valuation_glue (hV : _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.ValuativeGluingOfNormalCrossings.{u}) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ArcsSncOverCharts.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hE hEI hD _hFF hFS
    hP hYc mc cc hspan hunit c c' hc hc' _ _ _ ρ _ g hg
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp
      (algebraMap k (Q.Chart hc hc'))).toAlgebra
  intro toR Tch
  have hco := hP.2.2.2.2.1
  have hCoh := hP.2.2.2.2.2.2.2.2.2.2 hco
  have hkR : ∀ c0 : k, algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) c0 =
      toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c0)) := fun c0 =>
    congrArg (algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g))) (_root_.Desingularization.FunctorialResolution.ChainConstruction.algebraMap_chart_base_field_eq Q hc hc' c0)
  have hPt : ∀ (κ : Type u) [Field κ] (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g) →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ),
      ∃ P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), P.eval = η.comp toR := fun κ _ η => _root_.Desingularization.FunctorialResolution.ChainConstruction.exists_formalPoint_of_chart_map Q hc hc' κ η
  have hcharts : ∀ 𝔭 : Ideal (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)), 𝔭.IsPrime → Tch ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ)
        (u : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) (ρ g)) (u₁ : A₁) (Φ : Localization.Away u ≃+* Localization.Away u₁),
        u ∉ 𝔭 ∧ _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IsNormalCrossingsValuativeChart Tch (_root_.Desingularization.FunctorialResolution.ChainConstruction.NormBound S Ach J d toR Tch) t₁ JS N u u₁ Φ := by
    intro 𝔭 h𝔭 hT𝔭
    obtain ⟨i, j, a', b', hi, hj, w₁, w₂, g', Jm, hg', u, u₁, Φ, hu𝔭, hΦS, hΦT⟩ :=
      _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fibre_regularity_local k p A K hft hred 𝔈 IS Q q m S T6 s e hR hE hEI hD 0 0 c c' hc hc' (ρ g) hg 𝔭 h𝔭 hT𝔭
    exact tube_snc_chart hFS hP hYc toR Tch hkR hPt 𝔭 i j a' b' hi hj w₁ w₂ g' Jm hg' u u₁ Φ hu𝔭 hΦS hΦT
  obtain ⟨hN, hFn⟩ := hV k _ Tch (_root_.Desingularization.FunctorialResolution.ChainConstruction.NormBound S Ach J d toR Tch) (_root_.Desingularization.FunctorialResolution.ChainConstruction.normBound_unique S Ach J d hco hCoh toR Tch) hcharts
  have hJ : _root_.Desingularization.FunctorialResolution.jetIdealSet S Ach J d toR Tch = _root_.Desingularization.FunctorialResolution.ChainConstruction.boundedValuationSet Tch (_root_.Desingularization.FunctorialResolution.ChainConstruction.NormBound S Ach J d toR Tch) := _root_.Desingularization.FunctorialResolution.ChainConstruction.psiIdeal_eq_boundedValuationSet S Ach J d toR Tch
  refine ⟨(congrArg (fun X => _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (Ideal.span X) Tch) hJ).mpr hN, fun κ _ _ hκ η h0 h1 P hPe => ?_⟩
  refine (hFn κ hκ η h0 h1).elim fun r hr => ?_
  refine hr.1.elim fun P' hP' => ?_
  refine hP'.2.elim fun i₀ hi₀ => hi₀.elim fun y hy => ?_
  have hPP : P' = P := _root_.Desingularization.FunctorialResolution.ChainConstruction.formalPoint_ext P' P (RingHom.ext fun x => by rw [hPe, hP'.1])
  subst hPP
  exact ⟨i₀, y, hy.1, ((congrArg (_root_.Desingularization.FunctorialResolution.setNorm η) hJ).trans hr.2).trans hy.2⟩

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.TubeCharts
