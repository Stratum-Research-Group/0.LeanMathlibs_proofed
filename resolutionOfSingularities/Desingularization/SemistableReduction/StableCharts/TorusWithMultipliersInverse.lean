import Desingularization.SemistableReduction.StableCharts.BallNormTransferOfTorus
import Desingularization.SemistableReduction.StableCharts.StabilityCriteria
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem apply_eq_self_of_mem_adjoin_range (j : Ω ≃ₐ[k] Ω) (ha : ∀ i, j (a i) = a i) : ∀ x ∈ Algebra.adjoin k (Set.range a), j x = x := by
  have hle : Algebra.adjoin k (Set.range a) ≤ AlgHom.equalizer (j : Ω →ₐ[k] Ω) (AlgHom.id k Ω) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ha i
  intro x hx
  exact hle hx

theorem apply_eq_self_of_mem_centerAdjoinRange (j : Ω ≃ₐ[k] Ω) (ha : ∀ i, j (a i) = a i) : ∀ x ∈ localizationAtCenterAdjoinRange k a, j x = x := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  rw [map_div₀, apply_eq_self_of_mem_adjoin_range j ha g hg, apply_eq_self_of_mem_adjoin_range j ha h hh]

theorem isTorusWithMultipliers_symm (hStabilityCriteriaHold : StabilityCriteriaHold k Ω) (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : LaterGaussExtension Y)
    (w w' : Fin (Z.m + 1) → productChartRing X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusWithMultipliers Z w g₁) (hst : IsStableInHenselization Z.R₁ a g₁)
    (hw' : ∀ i, (w' i : Ω) * w i = 1) (hw'T : ∀ i, (w' i : Ω) ∈ localizationAtCenterAdjoinRange k a) : IsTorusWithMultipliers Z w' g₁.symm := by
  have hiso : ∀ z, ‖g₁.symm z‖ = ‖z‖ := fun z => by
    rw [← hg.iso (g₁.symm z), AlgEquiv.apply_symm_apply]
  have hsa : ∀ i, g₁.symm (a i) = a i := fun i => by
    rw [AlgEquiv.symm_apply_eq]
    exact (hg.fixa i).symm
  refine ⟨hiso, hsa, fun f => by rw [AlgEquiv.symm_apply_eq]; exact (hg.fixes_base f).symm, fun i => ?_, hw'T,
    fun f hf => (hst.1 f hf).2, fun i => ?_⟩
  · rw [AlgEquiv.symm_apply_eq, map_mul, hg.vars, apply_eq_self_of_mem_centerAdjoinRange g₁ hg.fixa _ (hw'T i), mul_assoc,
      mul_comm (w i : Ω), hw', mul_one]
  · have hSt := ((hStabilityCriteriaHold _ Z.R₁ N a g₁ (MonomialElements.isGaussTuple_fieldRange_extendedEmbedding Z) hg.iso hg.fixa).1).1 hst
    obtain ⟨C', hC', -⟩ := hP1 _ Z.R₁ N a (MonomialElements.isGaussTuple_fieldRange_extendedEmbedding Z)
    obtain ⟨⟨S₁, hS₁, -, -, hinv⟩, -⟩ := hLF _ C'
    have hL : localHenselization (normValuation Ω) (productChartRing Z.R₁ a) = localHenselization (normValuation Ω) (Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) :=
      localHenselization_centerSubalgebra _ _
    have hS₁' : (S₁ : Set Ω) = localHenselization (normValuation Ω) (productChartRing Z.R₁ a) := by rw [hS₁, hC']
    have hx0 : Z.R₁.x i ≠ 0 := Z.R₁.valIndep.1 i
    set c := g₁ (Z.R₁.x i) / Z.R₁.x i with hc
    have hcm : c ∈ S₁ := by
      rw [← SetLike.mem_coe, hS₁']
      exact hg.stab.2 i
    have hc1 : normValuation Ω c = 1 := by
      have h1 : ‖c‖ = 1 := by rw [hc, norm_div, hg.iso, div_self (norm_ne_zero_iff.2 hx0)]
      show ‖c‖₊ = 1
      exact NNReal.eq h1
    have hci : c⁻¹ ∈ localHenselization (normValuation Ω) (productChartRing Z.R₁ a) := by
      rw [← hS₁']
      exact hinv c hcm hc1
    rw [hL] at hci ⊢
    rw [← hSt.1] at hci
    obtain ⟨z, hz, hzc⟩ := hci
    have hzeq : g₁.symm (Z.R₁.x i) / Z.R₁.x i = z := by
      have e : g₁ z = (g₁ (Z.R₁.x i) / Z.R₁.x i)⁻¹ := hzc
      rw [inv_div] at e
      apply g₁.injective
      rw [map_div₀, AlgEquiv.apply_symm_apply, e]
    rw [hzeq]
    exact hz

end
end AutomorphismPoints
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
