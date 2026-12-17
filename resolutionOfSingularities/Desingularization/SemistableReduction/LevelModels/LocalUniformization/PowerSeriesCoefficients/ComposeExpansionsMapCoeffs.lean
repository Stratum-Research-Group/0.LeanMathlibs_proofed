import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CommutationLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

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

theorem composeExpansions_mapCoeffs (i : K →ₐ[k] K') {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K)
    (τ₁' : K' → MvPowerSeries σ₁ K') (τ₂' : K' → MvPowerSeries σ₂ K')
    (h₁ : ∀ x, τ₁' (i x) = mapCoeffs i (τ₁ x)) (h₂ : ∀ x, τ₂' (i x) = mapCoeffs i (τ₂ x)) (x : K) :
    composeExpansions τ₁' τ₂' (i x) = mapCoeffs i (composeExpansions τ₁ τ₂ x) := by
  ext d
  rw [coeff_composeExpansions, coeff_mapCoeffs, coeff_composeExpansions, h₂, coeff_mapCoeffs, h₁, coeff_mapCoeffs]

theorem fst_eq_zero_and_snd_eq_zero_iff {σ₁ σ₂ : Type} (d : (σ₁ ⊕ σ₂) →₀ ℕ) :
    ((Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) ↔ d = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    ext s
    cases s with
    | inl x => have := congrArg (fun g => g x) h1; simpa using this
    | inr y => have := congrArg (fun g => g y) h2; simpa using this
  · rintro rfl
    constructor <;> ext <;> simp

theorem composeExpansions_C {L : Type u} [Field L] {σ₁ σ₂ : Type} (τ₁ : L → MvPowerSeries σ₁ L)
    (τ₂ : L → MvPowerSeries σ₂ L) (c : L) (hz : τ₁ 0 = 0) (h₁ : τ₁ c = C c) (h₂ : τ₂ c = C c) :
    composeExpansions τ₁ τ₂ c = C c := by
  classical
  ext d
  rw [coeff_composeExpansions, h₂, coeff_C, coeff_C]
  by_cases hd : d = 0
  · have := (fst_eq_zero_and_snd_eq_zero_iff d).2 hd
    rw [if_pos this.2, h₁, coeff_C, if_pos this.1, if_pos hd]
  · rw [if_neg hd]
    split_ifs with h2
    · rw [h₁, coeff_C, if_neg]
      intro h1; exact hd ((fst_eq_zero_and_snd_eq_zero_iff d).1 ⟨h1, h2⟩)
    · rw [hz, map_zero]

theorem coeff_renameEquiv {L : Type u} [Field L] {σ τ : Type} (e : σ ≃ τ) (F : MvPowerSeries σ L) (d : τ →₀ ℕ) :
    coeff d (renameEquiv L e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext t; rw [Finsupp.embDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain]
    simp
  conv_lhs => rw [hd]
  rw [renameEquiv_apply]
  exact coeff_embDomain_rename e.toEmbedding F _

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CommutationLiftsToCube
