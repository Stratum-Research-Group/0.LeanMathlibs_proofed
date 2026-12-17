import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem mapCoeffs_eq_map (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) :
    mapCoeffs i F = MvPowerSeries.map (i : K →+* K') F := by
  ext d; rw [coeff_mapCoeffs, coeff_map]; rfl

theorem mapCoeffs_X (i : K →ₐ[k] K') {σ : Type} (s : σ) : mapCoeffs i (X s : MvPowerSeries σ K) = X s := by
  rw [mapCoeffs_eq_map, map_X]

theorem coeff_composeExpansions {L : Type u} [Field L] {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L)
    (τ₂ : L → MvPowerSeries σ₂ L) (f : L) (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    coeff d (composeExpansions τ₁ τ₂ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) := rfl
end

theorem coeff_rename_eq_zero_of_forall_ne_embDomain {R : Type*} [CommSemiring R] {α β : Type} (E : α ↪ β) (F : MvPowerSeries α R)
    (d : β →₀ ℕ) (h : ¬ ∃ d₀, d = Finsupp.embDomain E d₀) : coeff d (rename E F) = 0 := by
  apply coeff_rename_eq_zero
  rintro ⟨d₀, hd₀⟩
  exact h ⟨d₀, by rw [Finsupp.embDomain_eq_mapDomain]; exact hd₀.symm⟩

theorem sumFinsuppEquivProdFinsupp_embDomain_sumMap {α₁ α₂ β₁ β₂ : Type} (e₁ : α₁ ↪ β₁) (e₂ : α₂ ↪ β₂) (d₀ : (α₁ ⊕ α₂) →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.embDomain (e₁.sumMap e₂) d₀) =
      (Finsupp.embDomain e₁ (Finsupp.sumFinsuppEquivProdFinsupp d₀).1,
        Finsupp.embDomain e₂ (Finsupp.sumFinsuppEquivProdFinsupp d₀).2) := by
  refine Prod.ext ?_ ?_
  · ext s
    rw [Finsupp.fst_sumFinsuppEquivProdFinsupp]
    by_cases hs : ∃ a, e₁ a = s
    · obtain ⟨a, rfl⟩ := hs
      show Finsupp.embDomain (e₁.sumMap e₂) d₀ ((e₁.sumMap e₂) (Sum.inl a)) = _
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]; rfl
    · rw [Finsupp.embDomain_of_notMem_range, Finsupp.embDomain_of_notMem_range]
      · exact fun ⟨a, ha⟩ => hs ⟨a, ha⟩
      · rintro ⟨x, hx⟩
        cases x with
        | inl a => exact hs ⟨a, Sum.inl.inj hx⟩
        | inr a => cases hx
  · ext s
    rw [Finsupp.snd_sumFinsuppEquivProdFinsupp]
    by_cases hs : ∃ a, e₂ a = s
    · obtain ⟨a, rfl⟩ := hs
      show Finsupp.embDomain (e₁.sumMap e₂) d₀ ((e₁.sumMap e₂) (Sum.inr a)) = _
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]; rfl
    · rw [Finsupp.embDomain_of_notMem_range, Finsupp.embDomain_of_notMem_range]
      · exact fun ⟨a, ha⟩ => hs ⟨a, ha⟩
      · rintro ⟨x, hx⟩
        cases x with
        | inl a => cases hx
        | inr a => exact hs ⟨a, Sum.inr.inj hx⟩

theorem eq_embDomain_sumMap {α₁ α₂ β₁ β₂ : Type} (e₁ : α₁ ↪ β₁) (e₂ : α₂ ↪ β₂) (d : (β₁ ⊕ β₂) →₀ ℕ)
    (d₁ : α₁ →₀ ℕ) (d₂ : α₂ →₀ ℕ) (h₁ : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = Finsupp.embDomain e₁ d₁)
    (h₂ : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = Finsupp.embDomain e₂ d₂) :
    d = Finsupp.embDomain (e₁.sumMap e₂) (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂)) := by
  apply Finsupp.sumFinsuppEquivProdFinsupp.injective
  rw [sumFinsuppEquivProdFinsupp_embDomain_sumMap, Equiv.apply_symm_apply]
  exact Prod.ext h₁ h₂

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem composeExpansions_map_eq_rename_mapCoeffs (i : K →ₐ[k] K') {σ₁ σ₂ σ₁' σ₂' : Type} (e₁ : σ₁ ↪ σ₁') (e₂ : σ₂ ↪ σ₂')
    (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (τ₁' : K' →ₐ[k] MvPowerSeries σ₁' K')
    (τ₂' : K' → MvPowerSeries σ₂' K')
    (h₁ : ∀ x, τ₁' (i x) = rename e₁ (mapCoeffs i (τ₁ x))) (h₂ : ∀ x, τ₂' (i x) = rename e₂ (mapCoeffs i (τ₂ x)))
    (x : K) : composeExpansions τ₁' τ₂' (i x) = rename (e₁.sumMap e₂) (mapCoeffs i (composeExpansions τ₁ τ₂ x)) := by
  ext d
  rw [coeff_composeExpansions, h₂]
  by_cases hd₂ : ∃ d₂, (Finsupp.sumFinsuppEquivProdFinsupp d).2 = Finsupp.embDomain e₂ d₂
  · obtain ⟨d₂, hd₂⟩ := hd₂
    rw [hd₂, coeff_embDomain_rename, coeff_mapCoeffs, h₁]
    by_cases hd₁ : ∃ d₁, (Finsupp.sumFinsuppEquivProdFinsupp d).1 = Finsupp.embDomain e₁ d₁
    · obtain ⟨d₁, hd₁⟩ := hd₁
      rw [hd₁, coeff_embDomain_rename, coeff_mapCoeffs, eq_embDomain_sumMap e₁ e₂ d d₁ d₂ hd₁ hd₂,
        coeff_embDomain_rename, coeff_mapCoeffs, coeff_composeExpansions, Equiv.apply_symm_apply]
    · rw [coeff_rename_eq_zero_of_forall_ne_embDomain e₁ _ _ hd₁, coeff_rename_eq_zero_of_forall_ne_embDomain]
      rintro ⟨d₀, rfl⟩
      exact hd₁ ⟨_, by rw [sumFinsuppEquivProdFinsupp_embDomain_sumMap]⟩
  · rw [coeff_rename_eq_zero_of_forall_ne_embDomain e₂ _ _ hd₂, map_zero, coeff_zero, coeff_rename_eq_zero_of_forall_ne_embDomain]
    rintro ⟨d₀, rfl⟩
    exact hd₂ ⟨_, by rw [sumFinsuppEquivProdFinsupp_embDomain_sumMap]⟩
end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusCommutationLiftsToCube
