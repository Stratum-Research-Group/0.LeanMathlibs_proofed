import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FormalFlows.EmbeddingPairChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ChartExtension
namespace FieldRangeTransport
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_sub_lt_one_of_isInUnitBall {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (hπ : IsInUnitBall (normValuation Ω) S x π) :
    ∀ f : S, ‖π f - f‖ < 1 := fun f => by
  have h := hπ.1 f
  have h' : ((normValuation Ω (π f - f) : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h
  simpa using h'

theorem exists_isIntegrallyClosed_le_productChartRing_lift (Qb ϑ : L →ₐ[k] Ω) (H₀ H : Finset L)
    (B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hB₀ : B₀ = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => Qb f) '' (H₀ : Set L)))
    (hH0 : H₀ ⊆ H) (hH : ∀ h ∈ H, ‖ϑ h‖ = ‖Qb h‖)
    (hlt : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (H₀ : Set L), ‖Qb y‖ < 1 → ‖ϑ y‖ < 1)
    (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange) (hR₁ : (R₁.R : Set Ω) = localizationAtCenter (normValuation Ω) B₀)
    (C' : ValuationChart (normValuation Ω) ϑ.fieldRange)
    (hC' : (C'.R : Set Ω) = localizationAtCenter (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set L))))
    (hN : ∀ f ∈ ϑ.fieldRange, IsIntegral C'.R f → f ∈ C'.R)
    {M : ℕ} (d d0 : Fin M → Ω) (hGd : IsGaussTuple (normValuation Ω) Qb.fieldRange.val d 1)
    (hGd0 : IsGaussTuple (normValuation Ω) ϑ.fieldRange.val d0 1) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : C'.R ≤ S) (U : Finset Ω)
    (hU : ∀ u ∈ U, ∃ p q : MvPolynomial (Fin M) B₀, ‖evalAlgHom B₀ d q‖ = 1 ∧ u = evalAlgHom B₀ d p / evalAlgHom B₀ d q ∧
      ∀ α, (∃ h : L, Qb h = ((p.coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) ∧ (∃ h : L, Qb h = ((q.coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖)) :
    ∃ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (ψ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), A ≤ productChartRing R₁ d ∧
    IsIntegrallyClosed A ∧ (↑U : Set Ω) ⊆ A ∧ (∀ i, d i ∈ A) ∧ (∀ h ∈ H₀, Qb h ∈ A) ∧
    (∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) ∧ (∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) ∧
    ValuationAtlases.IsAdmissiblePoint (ShiftedParameters.normLtOneIdeal A) (ψ : A →+* Ω) ∧
    (∀ (f : L) (f' : A), (f' : Ω) = Qb f → ψ f' = ϑ f ∧ ϑ f ∈ C'.R) ∧
    (∀ i (f' : A), (f' : Ω) = d i → ψ f' = d0 i) ∧
    ∀ (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω), IsInUnitBall (normValuation Ω) S C'.x π → ∀ d' : Fin M → Ω, (∀ i, ‖d' i - d0 i‖ < 1) →
      ∃ χ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f, ‖χ f - ψ f‖ < 1) ∧
        (∀ (f : L) (f' : A) (z : S), (f' : Ω) = Qb f → (z : Ω) = ϑ f → χ f' = π z) ∧
        ∀ i (f' : A), (f' : Ω) = d i → χ f' = d' i := by
  have hBR : ∀ x ∈ B₀, x ∈ R₁.R := fun x hx => by
    have : x ∈ (R₁.R : Set Ω) := by rw [hR₁]; exact mem_localizationAtCenter_of_mem hx
    exact this
  have hB1 : ∀ x ∈ B₀, ‖x‖ ≤ 1 := fun x hx => norm_le_one_of_mem_valuationChart_ring R₁ x (hBR x hx)
  let D := chartDataOfEmbeddingPair Qb ϑ H₀ H B₀ hB₀ hB1 hH0 hH hlt C' hC' d d0 hGd hGd0
  have hmem : ∀ f : L, Qb f ∈ D.L₁ := fun f => (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩ : Qb f ∈ Qb.fieldRange)
  have hσ : ∀ (x : D.L₁) (y : L), (x : Ω) = Qb y → D.σ x = ϑ y := fun x y h => compFieldRangeSymm_apply Qb ϑ x y h
  have hpres : ∀ (b : D.B₀) (h : L), Qb h = (b : Ω) → ‖ϑ h‖ = ‖Qb h‖ → ‖D.embeddingOnBaseRing b‖ = ‖(b : Ω)‖ := by
    intro b h hb hn
    rw [ChartExtensionData.embeddingOnBaseRing_apply, hσ _ h hb.symm, hn, hb]
  have hUA : ∀ u ∈ U, u ∈ D.pullbackRing ∧ ∀ f : D.pullbackRing, (f : Ω) = u → ‖(f : Ω)‖ = 1 → ‖D.embeddingOnPullbackRing f‖ = 1 := by
    intro u hu
    obtain ⟨p, q, hq, hpq, hc⟩ := hU u hu
    have hq' : ∀ α, ‖D.embeddingOnBaseRing (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖ := fun α => by
      obtain ⟨h, h1, h2⟩ := (hc α).2
      exact hpres _ h h1 h2
    have hp' : ∀ α, ‖D.embeddingOnBaseRing (p.coeff α)‖ = ‖((p.coeff α : D.B₀) : Ω)‖ := fun α => by
      obtain ⟨h, h1, h2⟩ := (hc α).1
      exact hpres _ h h1 h2
    refine ⟨hpq ▸ D.div_evalAlgHom_mem_pullbackRing p q hq hq', fun f hf h1 => ?_⟩
    exact D.norm_pullbackRingHom_eq_one_of_div_evalAlgHom p q hq (fun α => ⟨hq' α, hp' α⟩) f (hf.trans hpq) h1
  refine ⟨D.pullbackRing, D.embeddingOnPullbackRing, D.pullbackRing_le_centerSubalgebra R₁.R hBR, D.isIntegrallyClosed_pullbackRing hN, fun u hu => (hUA u hu).1, D.params_mem_pullbackRing,
    fun h hh => D.mem_pullbackRing_of_mem_baseRing ⟨Qb h, hmem h⟩
      (show Qb h ∈ B₀ by rw [hB₀]; exact Algebra.subset_adjoin ⟨h, hh, rfl⟩),
    fun f hf h1 => (hUA _ hf).2 f rfl h1, D.inv_mem_pullbackRing, D.pullbackRingHom_isAdmissible, fun f f' hf => ⟨?_, ?_⟩, D.pullbackRingHom_eq_targetParams, ?_⟩
  · rw [D.pullbackRingHom_eq_embedding ⟨Qb f, hmem f⟩ f' hf]
    exact hσ _ f rfl
  · have hm := D.embedding_mem_ring_of_coe_eq ⟨Qb f, hmem f⟩ f' hf
    have e : D.σ ⟨Qb f, hmem f⟩ = ϑ f := hσ _ f rfl
    rw [e] at hm
    exact hm
  · intro π hπ d' hd'
    obtain ⟨χ, h1, h2, h3⟩ := D.exists_algHom_pullbackRing_near_embedding S hS π (norm_sub_lt_one_of_isInUnitBall hπ) d' hd'
    refine ⟨χ, h1, fun f f' z hf hz => h2 ⟨Qb f, hmem f⟩ f' z hf ?_, h3⟩
    rw [hz]
    exact (hσ _ f rfl).symm

end
end FieldRangeTransport
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
