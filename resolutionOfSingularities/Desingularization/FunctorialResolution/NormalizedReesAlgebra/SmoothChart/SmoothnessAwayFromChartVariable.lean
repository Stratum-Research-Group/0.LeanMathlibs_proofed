import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGenerationOverPerfectFields
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ChartGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSmoothness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.DegreeZeroSubring
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.MonomialGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctionsAtPrime
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VariableTypes
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRegularity
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.SmoothnessAwayFromChartVariable
universe u

section

open IsLocalRing

section
set_option synthInstance.maxHeartbeats 400000
variable {A : Type u} [CommRing A]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_normalizedBlowupChart_mul_pow_eq (𝔟 : Ideal A) (f : A) (α : ℕ) {c : A} (hc : c ∈ 𝔟 ^ α) :
    ∃ t : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f,
      (t : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) f ^ α = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c := by
  have hmem := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_mul_invSelf_pow_mem_adjoin (K := FractionRing A) 𝔟 f α hc
  refine ⟨⟨algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c * IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) ^ α, ?_⟩, ?_⟩
  · rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : Algebra.adjoin A _))
  · show algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c * IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f) ^ α *
      algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) f ^ α = algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f) c
    rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.algebraMap_mul_invSelf_eq_one, one_pow, mul_one]

end

section
set_option synthInstance.maxHeartbeats 400000

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isGoodAtPrime_of_goodOff {A : Type u} [CommRing A] {r : ℕ} {f' : A} {N : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.FractionRingAway A f')} (𝔓 : Ideal N) [𝔓.IsPrime]
    (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (h : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime 𝔓) 𝔞 𝔡 d) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.IsGoodAtPrime 𝔓 𝔞 𝔡 d := by
  have e : algebraMap A (Localization.AtPrime 𝔓) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.toLocalizationAtPrime 𝔓 A := IsScalarTower.algebraMap_eq A N _
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular, e] at h
  exact h

end

section
set_option synthInstance.maxHeartbeats 400000

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isRegularLocalRing_degreeZeroSubring_localization {A : Type u} [CommRing A] {r : ℕ} (𝔟 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d α β : ℕ)
    (hα : 1 ≤ α)
    (hGood : ∀ f ∈ 𝔟, ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f)) [𝔓.IsPrime],
      ¬ (IS.map (algebraMap A _) ≤ 𝔓) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime 𝔓) 𝔞 𝔡 d)
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ α * IS ^ β) 𝔞 𝔡 d) IS) {n n' : ℕ} {m₁ m₂ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) {f s : A} (hf : f ∈ 𝔟) (hs : s ∈ IS)
    (τ : Fin r → Fin 4) (g : Fin r → A) (hg : ∀ D, g D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.idealOfType 𝔞 (𝔡 D) d (τ D))
    (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g * algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) s ∈ Q.piece (0, 1)) (P : Ideal (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy)) [P.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hz : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g ∈ Q.piece (1, 0) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_one_zero_of_mem hQ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_mem 𝔟 𝔞 IS 𝔡 d α β hf hs τ g hg)
  refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isRegularLocalRing_of_embedding_into_chartLocalization 𝔟 𝔞 IS 𝔡 d α β hα Q hQ h₁ h₂ τ g hg hy (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f).val
    Subtype.val_injective (fun c hc => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_normalizedBlowupChart_mul_pow_eq 𝔟 f α hc) ?_ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.isRegularLocalRing_localization_vertexRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.degreeZeroSubring Q h₁ h₂ hy).subtype
    Subtype.val_injective
    (RingHom.codRestrict ((_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway f (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.element_dvd_chartProduct hα β m₁ m₂ f s τ g)).comp
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f).val.toRingHom) _
      (fun t => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.fieldLocalizationToAway_mem_degreeZeroSubring_of_mem_normalizedBlowupChart 𝔟 𝔞 IS 𝔡 d α β hα Q hQ h₁ h₂ hf hs τ g hg hy t.2))
    (fun t => rfl) ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.inv_baseElement_mem_degreeZeroSubring Q h₁ h₂ hy hz⟩ (IsUnit.val_inv_mul _) ?_
    ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.scaled_mem_degreeZeroSubring Q h₁ h₂ hy hz (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.chartProduct_mem Q h₁ h₂ hy)⟩ ⟨_, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.inv_chartUnitValue_mem_degreeZeroSubring Q h₁ h₂ hy hz⟩ rfl
    (Subtype.ext (IsUnit.mul_val_inv _)) (fun e => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_homogeneous_of_mem_degreeZeroSubring Q h₁ h₂ hy e.2) P
  · intro 𝔓 _ hs𝔓
    exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isGoodAtPrime_of_goodOff 𝔓 𝔞 𝔡 d (hGood f hf 𝔓 fun hle => hs𝔓 (hle (Ideal.mem_map_of_mem _ hs)))
  · intro D i x hx
    have hz' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s (Function.update τ D i) (Function.update g D x) ∈ Q.piece (1, 0) := by
      refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_one_zero_of_mem hQ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_mem 𝔟 𝔞 IS 𝔡 d α β hf hs _ _ fun D' => ?_)
      by_cases hD : D' = D
      · subst hD; simpa using hx
      · rw [Function.update_of_ne hD, Function.update_of_ne hD]; exact hg D'
    have hm := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.scaled_mem_degreeZeroSubring Q h₁ h₂ hy hz hz'
    rw [show ((1 : ℕ), (0 : ℕ)).1 + ((1 : ℕ), (0 : ℕ)).2 = 1 from rfl, pow_one] at hm
    exact ⟨⟨_, hm⟩, rfl⟩

end

end

section

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.smooth_away_chartVariable : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary.{u} := by
  intro k _ _ A _ _ _ _ r 𝔟 𝔞 IS 𝔡 d α β hα hβ _ hGood Q hQ n n' m₁ m₂ h₁ h₂
  let _ : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  show RingHom.Smooth _
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.span_chart_generators_eq_top 𝔟 𝔞 IS 𝔡 d α β hα Q hQ h₁ h₂) ?_
  rintro ⟨x, f, hf, s, hs, τ, g, hg, h, rfl⟩
  have hz : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator α β f s τ g ∈ Q.piece (1, 0) := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_degree_one_zero_of_mem hQ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.chartGenerator_mem 𝔟 𝔞 IS 𝔡 d α β hf hs τ g hg)
  have hSS := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_of_perfectField k A (𝔟 ^ α * IS ^ β) 𝔞 IS 𝔡 d Q hQ).1
  exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.smooth_polynomial_to_away_of_smooth_degreeZero Q h₁ h₂ h hz k (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.baseToDegreeZero_comp_smooth Q h₁ h₂ h hz k hSS
    (fun P _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isRegularLocalRing_degreeZeroSubring_localization 𝔟 𝔞 IS 𝔡 d α β hα hGood Q hQ h₁ h₂ hf hs τ g hg h P))

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.SmoothnessAwayFromChartVariable
