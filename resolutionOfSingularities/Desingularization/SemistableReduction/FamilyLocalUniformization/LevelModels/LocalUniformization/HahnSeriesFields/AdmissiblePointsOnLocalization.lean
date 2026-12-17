import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.LetterMoveOnSecondChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ScaledParameterEvalHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AdmissiblePointsOnLocalization
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have e : x = (x - y) + y := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_eq hy.symm).ne, hy]
  exact max_eq_right h.le

theorem norm_div_sub_div_lt_one {s s₀ t t₀ : Ω} (hs : ‖s - s₀‖ < 1) (ht : ‖t - t₀‖ < 1) (hs₀ : ‖s₀‖ ≤ 1)
    (ht₀ : ‖t₀‖ = 1) (ht1 : ‖t‖ = 1) : ‖s / t - s₀ / t₀‖ < 1 := by
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht1; exact zero_ne_one ht1
  have ht₀0 : t₀ ≠ 0 := fun h => by rw [h, norm_zero] at ht₀; exact zero_ne_one ht₀
  have e : s / t - s₀ / t₀ = ((s - s₀) * t₀ + s₀ * (t₀ - t)) / (t * t₀) := by
    rw [div_sub_div _ _ ht0 ht₀0]; congr 1; ring
  rw [e, norm_div, norm_mul, ht1, ht₀, mul_one, div_one]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, ht₀, mul_one]; exact hs
  · rw [norm_mul]
    calc ‖s₀‖ * ‖t₀ - t‖ ≤ 1 * ‖t₀ - t‖ := mul_le_mul_of_nonneg_right hs₀ (norm_nonneg _)
      _ < 1 := by rw [one_mul, norm_sub_rev]; exact ht

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_admissiblePoints_on_localization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (c : Fin X.e → Ω) (π₁ π₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π₁)
    (hπ₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π₁') (hInSameUnitBall : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.InSameUnitBall Z.R₁.x π₁ π₁')
    (hd0 : ∀ i, ‖Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c i‖ ≤ 1) (v : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (hvd : ∀ i, ‖v i - Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c i‖ < 1)
    (hvR : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Z.R₁.R) (Dq Zs : Finset Ω)
    (hId : ∀ σ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f') →
      (∀ i (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z), (f : Ω) = Fin.append a Y.c i → σ f = Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c i) → ∀ f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, (f : Ω) ∈ Dq → ‖σ f‖ = 1)
    (hsp : ∀ σ₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, (f : Ω) ∈ Dq → ‖σ₀ f‖ = 1) →
        (∀ q : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) →
        ∀ z ∈ Zs, ∃ (F : (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀ →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀),
          Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀)) F ⟨z₀, hz₀⟩ ∧ F ((Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀).val : _ →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧
          (‖z₀‖ = 1 → z₀⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀)) :
    ∃ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (ψ₀ ψ : A →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω), (∀ f ∈ A, ‖f‖ ≤ 1) ∧ IsIntegrallyClosed A ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A ∧
      Z.R₁.R ≤ A ∧ (∀ i, Fin.append a Y.c i ∈ A) ∧
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ₀ : A →+* Ω) ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsAdmissiblePoint (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (ψ : A →+* Ω) ∧ (∀ f, ‖ψ f - ψ₀ f‖ < 1) ∧
      (∀ (f : A) (f₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁) ∧
      (∀ (f : A) (f₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π₁' f₁) ∧
      (∀ i (f : A), (f : Ω) = Fin.append a Y.c i → ψ₀ f = Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c i) ∧
      (∀ i (f : A), (f : Ω) = Fin.append a Y.c i → ψ f = v i) ∧
      ∀ z ∈ Zs, ∃ (F : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
        Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ⟨z₀, hz₀⟩ ∧ F (A.val : A →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧ (‖z₀‖ = 1 → z₀⁻¹ ∈ A) := by
  have : IsIntegrallyClosed (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.isIntegrallyClosed_chartSupParams hB
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, P₀ = π₁.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a)) :=
    ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Z.R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, P' = π₁'.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.chart_ring_le_productChartRing Z.R₁ a)) :=
    ⟨_, rfl⟩
  have hP₀s : ∀ f : Z.R₁.R, ‖P₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P₀ f‖ < 1) := fun f => by
    rw [hP₀]; exact hπ₁.1 _
  have hP's : ∀ f : Z.R₁.R, ‖P' f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P' f‖ < 1) := fun f => by
    rw [hP']; exact hπ₁'.1 _
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, σ₀ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P₀ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, σ = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams Z P' v := ⟨_, rfl⟩
  have hσ₀s : ∀ f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖σ₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ₀ f‖ < 1) := fun f => by
    rw [hσ₀]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_pointOnChartSupParams_le_one_and_lt_one P₀ hP₀s (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c) hd0 f
  have hσs : ∀ f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖σ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ f‖ < 1) := fun f => by
    rw [hσ]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_pointOnChartSupParams_le_one_and_lt_one P' hP's v hv f
  have hclose : ∀ f, ‖σ f - σ₀ f‖ < 1 := fun f => by
    rw [hσ, hσ₀]
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_sub_pointOnChartSupParams_lt_one P' P₀ (fun f => (hP₀s f).1) (fun f => ?_) v (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c) hv hd0 hvd f
    rw [hP', hP₀]; exact hInSameUnitBall.1 _
  have hσR₀ : ∀ (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ₀ f = π₁ f' := by
    intro f f' hf e
    rw [hσ₀, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams_apply_of_mem_chart P₀ _ f hf, hP₀]
    show π₁ _ = π₁ f'
    congr 1; exact Subtype.ext e
  have hσR : ∀ (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁' f' := by
    intro f f' hf e
    rw [hσ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams_apply_of_mem_chart P' _ f hf, hP']
    show π₁' _ = π₁' f'
    congr 1; exact Subtype.ext e
  have hσd₀ : ∀ i (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z), (f : Ω) = Fin.append a Y.c i → σ₀ f = Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y c i := fun i f hf => by
    rw [hσ₀]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams_apply_of_eq_append P₀ _ i f hf
  have hσd : ∀ i (f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z), (f : Ω) = Fin.append a Y.c i → σ f = v i := fun i f hf => by
    rw [hσ]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pointOnChartSupParams_apply_of_eq_append P' _ i f hf
  have hDq := hId σ₀ hσR₀ hσd₀
  have hsm₀ : ∀ q : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1 := fun q h => (hσ₀s q).2 h
  have hu : ∀ q : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖σ₀ q‖ = 1 → ‖σ q‖ = 1 := fun q h => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AdmissiblePointsOnLocalization.norm_eq_one_of_norm_sub_lt_one h (hclose q)
  have hne : ∀ {x : Ω}, ‖x‖ = 1 → x ≠ 0 := fun h e => by rw [e, norm_zero] at h; exact zero_ne_one h
  obtain ⟨ψ₀, hψ₀⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.exists_extension_localizationAtUnitNorm (σ₀ := σ₀) σ₀ (fun q h => hne h)
  obtain ⟨ψ, hψ⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.exists_extension_localizationAtUnitNorm (σ₀ := σ₀) σ (fun q h => hne (hu q h))
  have hle : ∀ q : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖(q : Ω)‖ ≤ 1 := fun q => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams_norm_le_one q
  obtain ⟨-, hAdm₀⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_le_one_and_isAdmissiblePoint_of_extension hle hsm₀ σ₀ (fun q => (hσ₀s q).1) hsm₀ (fun q h => h) ψ₀ hψ₀
  obtain ⟨-, hAdm⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_le_one_and_isAdmissiblePoint_of_extension hle hsm₀ σ (fun q => (hσs q).1) (fun q h => (hσs q).2 h) hu ψ hψ
  have hR1 : ∀ f ∈ Z.R₁.R, f ∈ Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀ := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.le_localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chart_ring_le_chartSupParams Z hf)
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀, ψ₀, ψ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_le_one_of_mem_localizationAtUnitNorm σ₀ hsm₀, Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.isIntegrallyClosed_localizationAtUnitNorm, ⟨fun r => hR1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartTwoRingHom_mem_chart_ring Z r),
    hR1 _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.secondScale_div_distinguishedVar_mem_chart Z), fun i => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.le_localizationAtUnitNorm (by simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.append_mem_chartSupParams Z (Fin.natAdd N i))⟩, hR1,
    fun i => Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.le_localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.append_mem_chartSupParams Z i), hAdm₀, hAdm, ?_, ?_, ?_, ?_, ?_, fun z hz => hsp σ₀ hDq hsm₀ z hz⟩
  · intro f
    obtain ⟨p, q, hq, e⟩ := (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.mem_localizationAtUnitNorm (σ₀ := σ₀)).1 f.2
    rw [hψ p q f hq e, hψ₀ p q f hq e]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AdmissiblePointsOnLocalization.norm_div_sub_div_lt_one (hclose p) (hclose q) (hσ₀s p).1 hq (hu q hq)
  · intro f f₁ e hf
    rw [hψ₀ ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chart_ring_le_chartSupParams Z hf⟩ 1 f (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements.norm_map_one σ₀) (by simp), map_one, div_one]
    exact hσR₀ _ f₁ hf e
  · intro f f₁ e hf
    rw [hψ ⟨f, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chart_ring_le_chartSupParams Z hf⟩ 1 f (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements.norm_map_one σ₀) (by simp), map_one, div_one]
    exact hσR _ f₁ hf e
  · intro i f e
    have hm : (f : Ω) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z := by rw [e]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.append_mem_chartSupParams Z i
    rw [hψ₀ ⟨f, hm⟩ 1 f (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements.norm_map_one σ₀) (by simp), map_one, div_one]
    exact hσd₀ i _ e
  · intro i f e
    have hm : (f : Ω) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z := by rw [e]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.append_mem_chartSupParams Z i
    rw [hψ ⟨f, hm⟩ 1 f (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements.norm_map_one σ₀) (by simp), map_one, div_one]
    exact hσd i _ e

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.AdmissiblePointsOnLocalization
