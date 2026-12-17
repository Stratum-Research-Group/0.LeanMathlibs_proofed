import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialBoundsOfTorusAutomorphism
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityOfGroundFields
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem apply_eq_self_of_mem_adjoin_range (j : Ω ≃ₐ[k] Ω) (ha : ∀ i, j (a i) = a i) : ∀ x ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a), j x = x := by
  have : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ AlgHom.equalizer ((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (AlgHom.id (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ha i
  exact fun x hx => this hx

theorem apply_eq_self_of_mem_localizedAdjoinRange (j : Ω ≃ₐ[k] Ω) (ha : ∀ i, j (a i) = a i) : ∀ x ∈ localizedAdjoinRange k a, j x = x := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  rw [map_div₀, apply_eq_self_of_mem_adjoin_range j ha g hg, apply_eq_self_of_mem_adjoin_range j ha h hh]

theorem isTorusElement_symm (hStabilityProperties : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (Z : LaterGaussExtension Y)
    (w w' : Fin (Z.m + 1) → productChartRing X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusElement Z w g₁) (hst : IsStable Z.R₁ a g₁)
    (hw' : ∀ i, (w' i : Ω) * w i = 1) (hw'T : ∀ i, (w' i : Ω) ∈ localizedAdjoinRange k a) : IsTorusElement Z w' g₁.symm := by
  have hiso : ∀ z, ‖g₁.symm z‖ = ‖z‖ := fun z => by
    rw [← hg.iso (g₁.symm z), AlgEquiv.apply_symm_apply]
  have hsa : ∀ i, g₁.symm (a i) = a i := fun i => by
    rw [AlgEquiv.symm_apply_eq]
    exact (hg.fixa i).symm
  refine ⟨hiso, hsa, fun f => by rw [AlgEquiv.symm_apply_eq]; exact (hg.fixes_baseField f).symm, fun i => ?_, hw'T,
    fun f hf => (hst.1 f hf).2, fun i => ?_⟩
  · rw [AlgEquiv.symm_apply_eq, map_mul, hg.vars, apply_eq_self_of_mem_localizedAdjoinRange g₁ hg.fixa _ (hw'T i), mul_assoc,
      mul_comm (w i : Ω), hw', mul_one]
  · have hSt := ((hStabilityProperties _ Z.R₁ N a g₁ (MonomialElements.isGaussTuple_extensionEmbedding_fieldRange Z) hg.iso hg.fixa).1).1 hst
    obtain ⟨C', hC', -⟩ := hP1 _ Z.R₁ N a (MonomialElements.isGaussTuple_extensionEmbedding_fieldRange Z)
    obtain ⟨⟨S₁, hS₁, -, -, hinv⟩, -⟩ := hLF _ C'
    have hL : localHenselization (normValuation Ω) (productChartRing Z.R₁ a) = localHenselization (normValuation Ω) (Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) :=
      localHenselization_centerSubalgebra _ _
    have hS₁' : (S₁ : Set Ω) = localHenselization (normValuation Ω) (productChartRing Z.R₁ a) := by rw [hS₁, hC']
    have hx0 : Z.R₁.x i ≠ 0 := Z.R₁.valIndep.1 i
    set c := g₁ (Z.R₁.x i) / Z.R₁.x i with hc
    have hcm : c ∈ S₁ := by
      rw [← SetLike.mem_coe, hS₁']
      exact hg.stab.2 i
    have hc1 : normValuation Ω c = 1 := by
      have : ‖c‖ = 1 := by rw [hc, norm_div, hg.iso, div_self (norm_ne_zero_iff.2 hx0)]
      show ‖c‖₊ = 1
      exact NNReal.eq this
    have hci : c⁻¹ ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a) := by
      rw [← hS₁']
      exact hinv c hcm hc1
    rw [hL] at hci ⊢
    rw [← hSt.1] at hci
    obtain ⟨z, hz, hzc⟩ := hci
    have : g₁.symm (Z.R₁.x i) / Z.R₁.x i = z := by
      have e : g₁ z = (g₁ (Z.R₁.x i) / Z.R₁.x i)⁻¹ := hzc
      rw [inv_div] at e
      apply g₁.injective
      rw [map_div₀, AlgEquiv.apply_symm_apply, e]
    rw [this]
    exact hz

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
