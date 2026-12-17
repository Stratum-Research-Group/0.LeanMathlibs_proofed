import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ChartSupParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y}

theorem norm_le_one_of_mem_productChartRing (f : Ω) (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) : ‖f‖ ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf
  have h1' : ‖h‖ = 1 := by
    have : ‖h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]; rfl
  rw [norm_div, h1', div_one]
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams_norm_le_one ⟨g, hg⟩

theorem exists_eq_div_of_mem_localizationAtCenter (f : Ω) (hf : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c))) :
    ∃ p ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ∃ q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖q‖ = 1 ∧ f = p / q := by
  have hf' : f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z)) := hf
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_centerSubalgebra] at hf'
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  refine ⟨g, hg, h, hh, ?_, rfl⟩
  have : ‖h‖₊ = 1 := h1
  rw [← coe_nnnorm, this]; rfl

theorem norm_le_one_of_mem_localizationAtUnitNorm (σ₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hsm : ∀ q : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) :
    ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀, ‖f‖ ≤ 1 := fun f hf =>
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_le_one_of_mem_productChartRing f (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm_le_centerSubalgebra (fun q => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams_norm_le_one q) hsm hf)

theorem exists_finset_isHenselianFunctionWithResidue (hSZ : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.HenselizationElemIsHenselianFunction k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (Zs : Finset Ω)
    (hZs : ∀ z ∈ Zs, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c))) :
    ∃ Dq : Finset Ω, (∀ q ∈ Dq, q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z ∧ ‖q‖ = 1) ∧
      ∀ σ₀ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ f : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, (f : Ω) ∈ Dq → ‖σ₀ f‖ = 1) →
        (∀ q : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) →
        ∀ z ∈ Zs, ∃ (F : (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀ →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀),
          Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀)) F ⟨z₀, hz₀⟩ ∧ F ((Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀).val : _ →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧
          (‖z₀‖ = 1 → z₀⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀) := by
  classical
  have hBle : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c), ‖f‖ ≤ 1 := fun f hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_le_one_of_mem_productChartRing f hf
  have hS := fun (z : Ω) (hz : z ∈ Zs) => hSZ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) hBle z (hZs z hz)
  choose U z0 hz0 hUc hzz hUA using hS
  let U' : Finset Ω := Zs.attach.biUnion fun z => U z.1 z.2
  have hU'c : ∀ f ∈ U', f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) := by
    intro f hf
    obtain ⟨z, -, hfz⟩ := Finset.mem_biUnion.1 hf
    exact hUc z.1 z.2 hfz
  have hfr := fun (f : Ω) (hf : f ∈ U') => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.exists_eq_div_of_mem_localizationAtCenter f (hU'c f hf)
  choose pp hpp qq hqq hq1 hpq using hfr
  let Dq : Finset Ω := U'.attach.biUnion fun f =>
    if ‖pp f.1 f.2‖ = 1 then {qq f.1 f.2, pp f.1 f.2} else {qq f.1 f.2}
  refine ⟨Dq, fun q hq => ?_, fun σ₀ hσ₀ hsm z hz => ?_⟩
  · obtain ⟨f, -, hqf⟩ := Finset.mem_biUnion.1 hq
    split_ifs at hqf with h
    · rcases Finset.mem_insert.1 hqf with rfl | h'
      · exact ⟨hqq f.1 f.2, hq1 f.1 f.2⟩
      · rw [Finset.mem_singleton] at h'; subst h'; exact ⟨hpp f.1 f.2, h⟩
    · rw [Finset.mem_singleton] at hqf; subst hqf; exact ⟨hqq f.1 f.2, hq1 f.1 f.2⟩
  · set A := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianCompatibility.localizationAtUnitNorm (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartSupParams Z) σ₀
    have hmem : ∀ f (hf : f ∈ U'), f ∈ A ∧ (‖f‖ = 1 → f⁻¹ ∈ A) := by
      intro f hf
      have hqD : qq f hf ∈ Dq := Finset.mem_biUnion.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, by
        split_ifs <;> simp⟩
      have hσq : ‖σ₀ ⟨qq f hf, hqq f hf⟩‖ = 1 := hσ₀ _ hqD
      refine ⟨⟨⟨pp f hf, hpp f hf⟩, ⟨qq f hf, hqq f hf⟩, hσq, hpq f hf⟩, fun h1 => ?_⟩
      have hp1 : ‖pp f hf‖ = 1 := by
        have e := congrArg norm (hpq f hf)
        rw [norm_div, hq1, div_one] at e
        rw [← e, h1]
      have hpD : pp f hf ∈ Dq := Finset.mem_biUnion.2 ⟨⟨f, hf⟩, Finset.mem_attach _ _, by simp [hp1]⟩
      have hσp : ‖σ₀ ⟨pp f hf, hpp f hf⟩‖ = 1 := hσ₀ _ hpD
      refine ⟨⟨qq f hf, hqq f hf⟩, ⟨pp f hf, hpp f hf⟩, hσp, ?_⟩
      show f⁻¹ = qq f hf / pp f hf
      conv_lhs => rw [hpq f hf]
      rw [inv_div]
    have hUA' : (↑(U z hz) : Set Ω) ⊆ A := fun f hf =>
      (hmem f (Finset.mem_biUnion.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hf⟩)).1
    have hzA : z0 z hz ∈ A := hUA' (hz0 z hz)
    obtain ⟨F, hF, hFv⟩ := hUA z hz A hUA' hzA (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.norm_le_one_of_mem_localizationAtUnitNorm σ₀ hsm) (fun f hf =>
      (hmem f (Finset.mem_biUnion.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hf⟩)).2)
    exact ⟨F, z0 z hz, hzA, hF, hFv, hzz z hz,
      (hmem _ (Finset.mem_biUnion.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, hz0 z hz⟩)).2⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
