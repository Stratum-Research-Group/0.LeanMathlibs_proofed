import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeMonomials
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem coeff_rename {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) (d : σ' →₀ ℕ) :
    coeff d (rename e F) = (by classical exact
      if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = d then coeff h.choose F else 0) := rfl

theorem rename_C_mul {σ σ' : Type} (e : σ → σ') (c : K) (F : MvPowerSeries σ K) :
    rename e (C c * F) = C c * rename e F := by
  classical
  ext d
  rw [MvPowerSeries.coeff_C_mul, coeff_rename, coeff_rename]
  split_ifs <;> simp [MvPowerSeries.coeff_C_mul]

theorem coeff_rename_mapDomain {σ σ' : Type} {e : σ → σ'} (he : Function.Injective e) (F : MvPowerSeries σ K)
    (d : σ →₀ ℕ) : coeff (Finsupp.mapDomain e d) (rename e F) = coeff d F := by
  classical
  rw [coeff_rename]
  have h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain e d₀ = Finsupp.mapDomain e d := ⟨d, rfl⟩
  rw [dif_pos h]
  have := Finsupp.mapDomain_injective he h.choose_spec
  simp only [this]
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem sumFinsuppEquivProdFinsupp_eq_zero_iff {α β : Type} (d : α ⊕ β →₀ ℕ) :
    ((Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) ↔ d = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    ext x
    rcases x with a | b
    · have := congrArg (fun f => f a) h1
      simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    · have := congrArg (fun f => f b) h2
      simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this
  · rintro rfl
    constructor <;> ext x <;> simp

theorem expansion_expansionOfList_one : ∀ l : List (LocalPresentation vk K), (expansionOfList l).τ 1 = 1
  | [] => by
    show C (1 : K) = 1
    exact map_one _
  | p :: l => by
    show composeExpansions p.τ (expansionOfList l).τ 1 = 1
    classical
    ext d
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((expansionOfList l).τ 1))) = coeff d 1
    rw [expansion_expansionOfList_one l, coeff_one d]
    have hs := sumFinsuppEquivProdFinsupp_eq_zero_iff d
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
    · rw [h2, coeff_zero_one, map_one, coeff_one]
      by_cases h1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
      · rw [if_pos h1, if_pos (hs.1 ⟨h1, h2⟩)]
      · rw [if_neg h1, if_neg (fun h => h1 (hs.2 h).1)]
    · rw [coeff_one, if_neg h2, map_zero, map_zero, if_neg (fun h => h2 (hs.2 h).2)]
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem C_inv_mul_apply_mul_eq_rename_map {σ σ' : Type} (i : K →ₐ[k] K') (e : σ → σ') (τ : K → MvPowerSeries σ K)
    (τ' : K' → MvPowerSeries σ' K') (hτ : ∀ f, τ' (i f) = rename e (MvPowerSeries.map i.toRingHom (τ f)))
    (n u : K) : C (i n)⁻¹ * τ' (i n * i u) = rename e (MvPowerSeries.map i.toRingHom (C n⁻¹ * τ (n * u))) := by
  rw [← map_mul, hτ, map_mul, MvPowerSeries.map_C, rename_C_mul]
  congr 2
  simp

theorem C_inv_mul_apply_mul_one_eq_one_add_X {σ' : Type} (τ' : K' → MvPowerSeries σ' K') (w : K') (x : σ') (hw : w ≠ 0)
    (h : τ' w = C w * (1 + X x)) : C w⁻¹ * τ' (w * 1) = 1 + X x := by
  rw [mul_one, h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one, one_mul]

theorem isUnitIn_map (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (hle : R.map (i.restrictScalars vk.integer) ≤ z)
    (c : K) (hc : IsUnitIn R c) : IsUnitIn z (i c) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨hle ⟨c, h1, rfl⟩, by simpa using h2, ?_⟩
  rw [← map_inv₀]
  exact hle ⟨c⁻¹, h3, rfl⟩

theorem hasUnitCoeff_rename_map {σ σ' : Type} (i : K →ₐ[k] K') {e : σ → σ'} (he : Function.Injective e)
    (R : Subalgebra vk.integer K) (z : Subalgebra vk.integer K') (hle : R.map (i.restrictScalars vk.integer) ≤ z) (F : MvPowerSeries σ K)
    (hF : HasUnitCoeff R F) : HasUnitCoeff z (rename e (MvPowerSeries.map i.toRingHom F)) := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨Finsupp.mapDomain e d, ?_⟩
  rw [coeff_rename_mapDomain he, MvPowerSeries.coeff_map]
  exact isUnitIn_map i R z hle _ hd

theorem hasUnitCoeff_one {σ : Type} (z : Subalgebra vk.integer K') : HasUnitCoeff z (1 : MvPowerSeries σ K') :=
  ⟨0, by rw [coeff_zero_one]; exact ⟨z.one_mem, one_ne_zero, by rw [inv_one]; exact z.one_mem⟩⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeMonomials
