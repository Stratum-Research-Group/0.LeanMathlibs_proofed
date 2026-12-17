import Desingularization.FunctorialResolution.ChainConstruction.NormBounds
import Desingularization.FunctorialResolution.FormalTubes.NormalCharts.FiniteTypeNormal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

lemma algebraMap_chart_base_field_eq {k A K : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (c0 : k) :
    algebraMap k (Q.Chart h₁ h₂) c0 = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (algebraMap A Q.bigradedAlgebra (algebraMap k A c0)) := by
  rfl

lemma exists_formalPoint_of_chart_map {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {R : Type u} [CommRing R] [Algebra (Q.Chart h₁ h₂) R]
    (κ : Type u) [Field κ] (η : R →+* HahnRing κ) :
    ∃ P : Q.FibrePoint (HahnRing κ), P.eval = η.comp ((algebraMap (Q.Chart h₁ h₂) R).comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))) := by
  refine ⟨⟨η.comp ((algebraMap (Q.Chart h₁ h₂) R).comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))),
    n, n', m₁, m₂, h₁, h₂, ?_⟩, rfl⟩
  rw [← map_mul]
  exact (IsLocalization.Away.algebraMap_isUnit (Q.generator h₁ * Q.generator h₂)).map
    (η.comp (algebraMap (Q.Chart h₁ h₂) R))

lemma tube_chart_conditions (hFF : ArcsLiftToCharts.{u}) {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [Algebra k A]
    [CommRing K] [Algebra A K] {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}
    {T6 : S.TubeCover} {hρ : IsRepresentation S.ρ} {F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)} {ι Λ : Type} [Fintype ι] [Fintype Λ]
    {Ach : ι → Subalgebra k S.AmbientFunctionField} {ci cj : Λ → ι} {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    {J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ} (hP : JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d)
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R)
    (hkR : ∀ c : k, algebraMap k R c = toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c)))
    (hPt : ∀ (κ : Type u) [Field κ] (η : R →+* HahnRing κ), ∃ P : Q.FibrePoint (HahnRing κ), P.eval = η.comp toR) (𝔭 : Ideal R)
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
      (Φ : Localization.Away u ≃+* Localization.Away u₁), u ∉ 𝔭 ∧ IsValuativeChart Tch (NormBound S Ach J d toR Tch) t₁ JS N u u₁ Φ := by
  letI : Algebra k ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) :=
    ((algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)).comp
      (algebraMap k (Q.Chart w₁ w₂))).toAlgebra
  obtain ⟨JS, hJS, hfun⟩ := hP.2.2.2.2.2.2.2.2.2.1 i j a' b' hi hj w₁ w₂ g' Jm hg'
  have hNR := hFF k A K Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d hP i j a' b' hi hj w₁ w₂ g' Jm hg' JS hJS hfun
  have hprop := chartsFiniteTypeAndNormal k (Q.Chart w₁ w₂) (T6.chart i j a' b' hi hj w₁ w₂).fiberData (S.TubeRing i j)
    (T6.chart i j a' b' hi hj w₁ w₂).embeddingData 0 0 0 ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.jacobianDet g' Jm)
  have hft : Algebra.FiniteType k ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) := hprop.2.2.1
  have hic : IsIntegrallyClosed ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) := hprop.2.2.2
  have hN : IsNoetherianRing ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) :=
    Algebra.FiniteType.isNoetherianRing k _
  have hT₁ : algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)
      (T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter ∈
      nonZeroDivisors ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) := by
    have hu := IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away ((T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter *
        (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.restriction
          ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.jacobianDet g' Jm)))
      ((T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter *
        (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.restriction
          ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.jacobianDet g' Jm))
    rw [map_mul] at hu
    have hu' := isUnit_of_mul_isUnit_left hu
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun x hx => Subtype.ext ?_, fun x hx => Subtype.ext ?_⟩
    · exact (hu'.mul_right_eq_zero).1 (congrArg Subtype.val hx)
    · exact (hu'.mul_left_eq_zero).1 (congrArg Subtype.val hx)
  have hkA : ∀ c : k, algebraMap k ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) c =
      ((algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)).comp
        (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂))) (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) := by
    intro c
    rw [RingHom.comp_apply, ← algebraMap_chart_base_field_eq Q w₁ w₂ c]
    rfl
  exact ⟨_, inferInstance, this, _, JS, k₀ * d, u, u₁, Φ, hu𝔭,
    chart_of_tube_localization S Ach J d toR Tch
      ((algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm)).comp
        (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂))) _ u u₁ Φ hΦS hΦT hkR hkA JS (k₀ * d) hJS hNR hN hic hft hT₁ hPt hfun⟩

private lemma exists_valuativeChart_of_tube_localization (hFF : ArcsLiftToCharts.{u}) {k A K : Type u} [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]
    {S : JetSetup k A K Q q m} {T6 : S.TubeCover} {hρ : IsRepresentation S.ρ}
    {F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)} {ι Λ : Type} [Fintype ι] [Fintype Λ]
    {Ach : ι → Subalgebra k S.AmbientFunctionField} {ci cj : Λ → ι}
    {hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    {J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField} {k₀ d : ℕ} (hP : JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d)
    {R : Type u} [CommRing R] [Algebra k R] (toR : Q.bigradedAlgebra →+* R) (Tch : R)
    (hkR : ∀ c : k, algebraMap k R c = toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c)))
    (hPt : ∀ (κ : Type u) [Field κ] (η : R →+* HahnRing κ), ∃ P : Q.FibrePoint (HahnRing κ), P.eval = η.comp toR) (𝔭 : Ideal R)
    (hx : ∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
      (w₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (w₂ : S.jetElements j ∈ Q.piece (0, b' + 1))
      (g' : Fin (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.codim → S.TubeRing i j)
      (Jm : Fin (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.codim ↪ Fin (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.numCoords)
      (_ : ∀ ι', g' ι' ∈ (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.vanishingIdeal S.tubeLevel) (u : R)
      (u₁ : (T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (Φ : Localization.Away u ≃+* Localization.Away u₁),
      u ∉ 𝔭 ∧
      (∀ x : Q.bigradedAlgebra, Φ (algebraMap R (Localization.Away u) (toR x)) =
        algebraMap ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (Localization.Away u₁)
          (algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) x))) ∧
      Φ (algebraMap R (Localization.Away u) Tch) =
        algebraMap ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (Localization.Away u₁)
          (algebraMap (Q.Chart w₁ w₂) ((T6.chart i j a' b' hi hj w₁ w₂).embeddingData.fittingChartAt g' Jm) (T6.chart i j a' b' hi hj w₁ w₂).fiberData.parameter)) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
      (Φ : Localization.Away u ≃+* Localization.Away u₁), u ∉ 𝔭 ∧ IsValuativeChart Tch (NormBound S Ach J d toR Tch) t₁ JS N u u₁ Φ := by
  obtain ⟨i, j, a', b', hi, hj, w₁, w₂, g', Jm, hg', u, u₁, Φ, hu, hΦS, hΦT⟩ := hx
  exact tube_chart_conditions hFF hP toR Tch hkR hPt 𝔭 i j a' b' hi hj w₁ w₂ g' Jm hg' u u₁ Φ hu hΦS hΦT

theorem formalRegularity_of_localization_gluing (hL : TubeChartLocalization.{u}) (hV : ValuationBoundGluing.{u}) : NormalizedChartRegularity.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hRees hDim
    hFF hP mc cc hspan hnz c c' hc hc' hc𝔠 hc'𝔠 ρ hinv g hg toR Tch
  letI : Algebra k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q hc hc' s e) (ρ g)) :=
    ((algebraMap (Q.Chart hc hc') (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart
      (weightedFittingIdeal k Q hc hc' s e) (ρ g))).comp (algebraMap k (Q.Chart hc hc'))).toAlgebra
  have hkR : ∀ c0 : k, algebraMap k (_root_.Desingularization.FunctorialResolution.normalizedBlowupChart
      (weightedFittingIdeal k Q hc hc' s e) (ρ g)) c0 = toR (algebraMap A Q.bigradedAlgebra (algebraMap k A c0)) := by
    intro c0
    show algebraMap (Q.Chart hc hc') _ (algebraMap k (Q.Chart hc hc') c0) = _
    rw [algebraMap_chart_base_field_eq Q hc hc' c0]
    rfl
  have hPt : ∀ (κ : Type u) [Field κ] (η : _root_.Desingularization.FunctorialResolution.normalizedBlowupChart
      (weightedFittingIdeal k Q hc hc' s e) (ρ g) →+* HahnRing κ), ∃ P : Q.FibrePoint (HahnRing κ), P.eval = η.comp toR :=
    fun κ _ η => exists_formalPoint_of_chart_map Q hc hc' κ η
  have hco := hP.2.2.2.2.1
  have hCoh := hP.2.2.2.2.2.2.2.2.2.2 hco
  obtain ⟨hreg, hnorm⟩ := hV k _ Tch (NormBound S Ach J d toR Tch) (normBound_unique S Ach J d hco hCoh toR Tch) (by
    intro 𝔭 hp hmem
    exact exists_valuativeChart_of_tube_localization hFF hP toR Tch hkR hPt 𝔭
      (hL k A K hft hred 𝔠 IS Q q m S T6 s e hRees hDim 0 0 _ _ hc hc' (ρ g) (Ideal.mem_comap.1 hg) 𝔭 hp hmem))
  rw [psiIdeal_eq_boundedValuationSet S Ach J d toR Tch]
  refine ⟨hreg, ?_⟩
  intro κ _ _ hκ η h0 h1 P hPe
  obtain ⟨r, ⟨P', hP'e, i₀, y, hy, hr⟩, hrn⟩ := hnorm κ hκ η h0 h1
  have hPP : P = P' := formalPoint_ext P P' (RingHom.ext fun x => (hPe x).trans (hP'e x).symm)
  subst hPP
  exact ⟨i₀, y, hy, hrn.trans hr⟩

end

end Desingularization.FunctorialResolution.ChainConstruction
