import Desingularization.SemistableReduction.StableCharts.LetterUnitDescent
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [Algebra k F] (𝒜 : Atlas k K v)

theorem exists_isDominatedBy_mem_chartRing_nnnorm_eq (i : 𝒜.ι) (Ψ : Finset K) (hΨ : ∀ ψ ∈ Ψ, v ψ ≤ 1) :
    ∃ j, 𝒜.le i j ∧ ∀ ψ ∈ Ψ, ∃ h : ψ ∈ 𝒜.R j, ∀ π ∈ 𝒜.centredPoints F j, ‖π ⟨ψ, h⟩‖₊ = v ψ := by
  classical
  obtain ⟨j, hij, hj⟩ := 𝒜.elu i (Ψ.erase 0) (Finset.notMem_erase 0 Ψ)
  refine ⟨j, hij, fun ψ hψ => ?_⟩
  by_cases h0 : ψ = 0
  · subst h0
    exact ⟨(𝒜.R j).zero_mem, fun π _ => by
      have : (⟨0, (𝒜.R j).zero_mem⟩ : 𝒜.R j) = 0 := rfl
      rw [this, map_zero]; simp⟩
  have hm : ψ ∈ Ψ.erase 0 := Finset.mem_erase.2 ⟨h0, hψ⟩
  obtain ⟨h1, u, hu, hv, a, ha⟩ := hj ψ hm
  have hR := h1 (hΨ ψ hψ)
  exact ⟨hR, fun π hπ => HenselianExtensionMap.nnnorm_apply_eq_valuation_of_eq_unit_mul_monomial 𝒜 hπ hR hu hv a ha⟩

theorem isActionExtension_of_isDominatedBy {e : ℕ} (ℓ : HenselianPointAction k v F e) {i' i j : 𝒜.ι} (h : 𝒜.le i' i) {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsActionExtension 𝒜 ℓ i j ν T) :
    IsActionExtension 𝒜 ℓ i' j ν (fun π => (T π).comp (Subring.inclusion (𝒜.le_R i' i h))) := by
  obtain ⟨⟨τ, h1, h2, h3⟩, h4, h5⟩ := hT
  refine ⟨⟨τ.comp (Subring.inclusion (𝒜.le_R i' i h)), fun b a ha => h1 _ a ha, fun b hb => h2 _ hb,
    fun b => h3 _⟩, fun π hπ σ hσ => HenselianExtensionMap.comp_inclusion_mem_centredPoints 𝒜 h (h4 π hπ σ hσ), fun P s hP hs => ?_⟩
  simp only
  rw [h5 P s hP hs, restrictPoint_comp_inclusion]

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
