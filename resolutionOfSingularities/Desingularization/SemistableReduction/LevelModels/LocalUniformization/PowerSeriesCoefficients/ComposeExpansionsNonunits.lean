import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AgreementModNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RenameEquiv
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem (hb : CommutativeAlgebra.SpecLocalizationProperties vk) {V : ModelSpace vk K} (hv : IsSeparatedVariety V) {z : Subalgebra vk.integer K} (hz : z ∈ V) :
    CommutativeAlgebra.IsLocalSubalgebra z := by
  obtain ⟨⟨s, -, -, -, hW⟩, -⟩ := hv
  rw [hW] at hz
  obtain ⟨A, -, hzA⟩ := Set.mem_iUnion₂.1 hz
  exact ((hb.spec_iff).1 hzA).1

theorem sumFinsuppEquivProdFinsupp_mapDomain_inl {σ β : Type} (d₀ : σ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ β) d₀) = (d₀, 0) := by
  ext a
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  · simp [Finsupp.mapDomain_of_notMem_range]

theorem sumFinsuppEquivProdFinsupp_of_mapDomain_inl_eq {σ β : Type} (d : σ ⊕ β →₀ ℕ) (d₀ : σ →₀ ℕ) (h : Finsupp.mapDomain Sum.inl d₀ = d) :
    d₀ = (Finsupp.sumFinsuppEquivProdFinsupp d).1 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  subst h
  rw [sumFinsuppEquivProdFinsupp_mapDomain_inl]
  exact ⟨rfl, rfl⟩

theorem coeff_rename_inl_of_snd_eq_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) :
    coeff d (rename (Sum.inl : σ → σ ⊕ β) F) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 F := by
  classical
  have hex : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d := by
    refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp d).1, ?_⟩
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    rw [sumFinsuppEquivProdFinsupp_mapDomain_inl]
    ext a
    · rfl
    · rw [h2]
  show (if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d then coeff h.choose F else 0) = _
  rw [dif_pos hex, (sumFinsuppEquivProdFinsupp_of_mapDomain_inl_eq d _ hex.choose_spec).1]

theorem coeff_rename_inl_eq_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0) : coeff d (rename (Sum.inl : σ → σ ⊕ β) F) = 0 := by
  classical
  have hex : ¬ ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d :=
    fun ⟨d₀, h⟩ => h2 (sumFinsuppEquivProdFinsupp_of_mapDomain_inl_eq d d₀ h).2
  show (if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d then coeff h.choose F else 0) = _
  rw [dif_neg hex]

theorem coeff_composeExpansions {σ β : Type} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (x : K) (d : σ ⊕ β →₀ ℕ) :
    coeff d (composeExpansions τ₁ τ₂ x) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ x))) := rfl

theorem coeff_composeExpansions_sub_rename_inl_mem_nonunitsIn {σ β : Type} {z : Subalgebra vk.integer K} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K)
    (h0 : ∀ f, constantCoeff (τ₂ f) = f) (n x : K)
    (hsmall : ∀ d₁ (d₂ : β →₀ ℕ), d₂ ≠ 0 → n⁻¹ * coeff d₁ (τ₁ (coeff d₂ (τ₂ x))) ∈ nonunitsIn z) :
    ∀ d, coeff d (C n⁻¹ * composeExpansions τ₁ τ₂ x - rename Sum.inl (C n⁻¹ * τ₁ x)) ∈ nonunitsIn z := by
  intro d
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [map_sub, coeff_rename_inl_of_snd_eq_zero _ d h2, coeff_C_mul, coeff_C_mul, coeff_composeExpansions, h2,
      coeff_zero_eq_constantCoeff_apply, h0, sub_self]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  · rw [map_sub, coeff_rename_inl_eq_zero _ d h2, sub_zero, coeff_C_mul, coeff_composeExpansions]
    exact hsmall _ _ h2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.AgreementModNonunits
