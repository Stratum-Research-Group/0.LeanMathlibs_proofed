import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.FormalFlows.ClosureField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.IntegrallyClosedChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryCentredPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.FieldRangeTransport Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ChartExtension
namespace IntegrallyClosedLocalRing
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_mvPolynomial_div_repr_of_subset_productChartRing {B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {L : IntermediateField k Ω} (R : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L)
    (hR : (R.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B₀) {M : ℕ} (d : Fin M → Ω) (U : Finset Ω)
    (hU : (↑U : Set Ω) ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing R d) :
    ∃ pU qU : Ω → MvPolynomial (Fin M) B₀, ∀ u ∈ U,
      ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.evalAlgHom B₀ d (qU u)‖ = 1 ∧ u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.evalAlgHom B₀ d (pU u) / Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.evalAlgHom B₀ d (qU u) := by
  classical
  have hrep : ∀ u ∈ U, ∃ p q : MvPolynomial (Fin M) B₀,
      ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.evalAlgHom B₀ d q‖ = 1 ∧ u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.evalAlgHom B₀ d p / Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.evalAlgHom B₀ d q :=
    fun u hu => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FieldRangeTransport.exists_eq_div_of_mem_productChartRing R hR d (hU hu)
  choose! pU qU hpq using hrep
  exact ⟨pU, qU, hpq⟩

theorem exists_preimage_of_mem_adjoin_image {L : IntermediateField k Ω} (Qb : L →ₐ[k] Ω) (s : Set L)
    (x : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Qb f) '' s)) : ∃ y : L, Qb y = x := by
  obtain ⟨y, -, hy⟩ := (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FieldRangeTransport.mem_adjoin_image_iff Qb _).1 x.2
  exact ⟨y, hy⟩

theorem exists_finset_preserving_norm_of_coeffs {L : IntermediateField k Ω} (Qb : L →ₐ[k] Ω) (H₀ : Finset L)
    (h1 : ∀ h ∈ H₀, ‖Qb h‖ ≤ 1) (B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hB₀ : ∀ x : B₀, ∃ y : L, Qb y = x) {M : ℕ}
    (U : Finset Ω) (pU qU : Ω → MvPolynomial (Fin M) B₀) :
    ∃ H : Finset L, H₀ ⊆ H ∧ ∀ ϑ : L →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖Qb h‖) →
      (∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set L), ‖Qb y‖ < 1 → ‖ϑ y‖ < 1) ∧
      ∀ u ∈ U, ∀ α, (∃ h : L, Qb h = (((pU u).coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) ∧
        (∃ h : L, Qb h = (((qU u).coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) := by
  classical
  obtain ⟨H, hH0, hTH, hlt⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FieldRangeTransport.exists_finset_norm_lt_one_of_norm_eq Qb H₀ h1
    (U.biUnion fun u => (pU u).support.image (fun α => Subtype.val ((pU u).coeff α)) ∪
      (qU u).support.image (fun α => Subtype.val ((qU u).coeff α))) (by
      intro t ht
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at ht
      obtain ⟨u, -, ⟨α, -, rfl⟩ | ⟨α, -, rfl⟩⟩ := ht
      · exact hB₀ _
      · exact hB₀ _)
  refine ⟨H, hH0, fun ϑ hHn => ⟨hlt ϑ hHn, fun u hu α => ⟨?_, ?_⟩⟩⟩
  · by_cases h0 : (pU u).coeff α = 0
    · exact ⟨0, by rw [h0, map_zero]; rfl, by rw [map_zero, map_zero]⟩
    · obtain ⟨h, hh, he⟩ := hTH _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨α, MvPolynomial.mem_support_iff.2 h0, rfl⟩)⟩)
      exact ⟨h, he, hHn h hh⟩
  · by_cases h0 : (qU u).coeff α = 0
    · exact ⟨0, by rw [h0, map_zero]; rfl, by rw [map_zero, map_zero]⟩
    · obtain ⟨h, hh, he⟩ := hTH _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨α, MvPolynomial.mem_support_iff.2 h0, rfl⟩)⟩)
      exact ⟨h, he, hHn h hh⟩

theorem existsIntegrallyClosedLocalRingOfPoint : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.ExistsIntegrallyClosedLocalRingOfPoint (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hctx U hU
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hC, hA, hAk, -, -, hG, hGQ, hR⟩ := hctx
  haveI := hC; haveI := hA; haveI := hAk
  have h1 : ∀ h ∈ H₀, ‖Z.Qb h‖ ≤ 1 := fun h hh => by
    have : Z.Qb h ∈ (Z.R₁.R : Set Ω) := by
      rw [hR]; exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FieldRangeTransport.mem_localizationAtCenter_of_mem (Algebra.subset_adjoin ⟨h, hh, rfl⟩)
    exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.norm_le_one_of_mem_valuationChart_ring Z.R₁ _ this
  obtain ⟨pU, qU, hpqU⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.IntegrallyClosedLocalRing.exists_mvPolynomial_div_repr_of_subset_productChartRing Z.R₁ hR (Fin.append a Y.c) U hU
  obtain ⟨H, hH0, hH⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.IntegrallyClosedLocalRing.exists_finset_preserving_norm_of_coeffs Z.Qb H₀ h1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.IntegrallyClosedLocalRing.exists_preimage_of_mem_adjoin_image Z.Qb _) U pU qU
  refine ⟨H, fun c ϑ C' S hgood hHn => ?_⟩
  obtain ⟨hth, hC', -, -, -, -, -, hS⟩ := hgood
  obtain ⟨hlt, hcf⟩ := hH ϑ hHn
  have hN : ∀ f ∈ ϑ.fieldRange, IsIntegral C'.R f → f ∈ C'.R :=
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartRingsNormal hB.ground) _ C'
  have hSle : C'.R ≤ S := fun f hf => by
    have : f ∈ (S : Set Ω) := by
      rw [hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization_of_mem_localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FieldRangeTransport.mem_localizationAtCenter_of_mem hf)
    exact this
  exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.FieldRangeTransport.exists_isIntegrallyClosed_le_productChartRing_lift Z.Qb ϑ H₀ H _ rfl hH0 hHn hlt Z.R₁ hR C' hC' hN (Fin.append a Y.c) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c)) hGQ
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.FieldRangeTransport.isGaussTuple_shiftedParamValues hB Z hj c ϑ hth hG) S hSle U fun u hu =>
      ⟨pU u, qU u, (hpqU u hu).1, (hpqU u hu).2, hcf u hu⟩

end
end IntegrallyClosedLocalRing
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
