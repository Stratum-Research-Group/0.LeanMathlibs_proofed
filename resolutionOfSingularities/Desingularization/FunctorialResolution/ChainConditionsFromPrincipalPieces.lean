import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.FunctorialResolution

noncomputable section

theorem map_eq_top_localization_of_not_le {A : Type u} [CommRing A] (I P : Ideal A) [P.IsPrime] (h : ¬ I ≤ P) :
    I.map (algebraMap A (Localization.AtPrime P)) = ⊤ := by
  obtain ⟨a, haI, haP⟩ := Set.not_subset.mp h
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ haI)
    (IsLocalization.map_units (Localization.AtPrime P) (⟨a, haP⟩ : P.primeCompl))

theorem chain_conditions_of_principal_pieces : ChainOfCanonicalChartChain.{u} := by
  intro k _ _ p _ _ j R W w G C hSS hSj hreg hprinc hcan
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hreg
  have hSinv : ∀ (Y : Desingularization.Functorial.Variety k), IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W,
      (singularLocusIdeal R W).map b₁.f.appTop.hom = (singularLocusIdeal R W).map b₂.f.appTop.hom := by
    intro Y hY b₁ b₂
    rw [hSS k p j R W Y G.isAffine hY b₁, hSS k p j R W Y G.isAffine hY b₂]
  refine ⟨C.numFirstCharts, C.firstGenerator, C.numSecondCharts, C.secondGenerator, C.numThirdCharts,
    C.thirdGenerator, ?_⟩
  dsimp only
  refine ⟨G.2, G.4, G.5, h2, hprinc, h3, h4, ?_, ?_, h5, ?_, h6, h7, h8, h9, ?_, hcan⟩
  · intro Y hY b₁ b₂
    simp only [h1, Ideal.map_mul, Ideal.map_pow, G.5 Y hY b₁ b₂, hSinv Y hY b₁ b₂]
  · rw [h1]
    exact Ideal.mul_le_right.trans Ideal.mul_le_right
  · refine ⟨2 * G.idealExponent, ?_, ?_⟩
    · rw [h1, two_mul, pow_add]
      exact Ideal.mul_mono Ideal.mul_le_left (Ideal.mul_le_left.trans Ideal.mul_le_left)
    · intro P _ hP
      have hT := map_eq_top_localization_of_not_le (singularLocusIdeal R W) P hP
      congr 1
      simp only [h1, Ideal.map_mul, Ideal.map_pow, hT, Ideal.top_pow, Ideal.mul_top, two_mul, pow_add]
  · intro i l l' Q hQp hQ
    exact @h10 i l l' Q hQp (hQ.trans hSj.ge)

end

end Desingularization.FunctorialResolution
