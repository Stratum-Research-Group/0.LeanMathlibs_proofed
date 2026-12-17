import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineNormRealization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.AffineValuationRepresentation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.IdealNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.RealizationOfRecovery
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.MinimalPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ValuationRealization
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.valuation_recovery : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ValuationRecovery.{u} p := by
  intro E φ hφ
  have hW : φ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.schemeAxiomaticCoordinates E.EE := hφ.1.1
  have : QuasiCompact E.s := E.qc
  have : IsSeparated E.s := E.sep
  have : CompactSpace E.EE := QuasiCompact.compactSpace_of_compactSpace E.s
  have : QuasiSeparatedSpace E.EE := quasiSeparatedSpace_of_quasiSeparated E.s
  have hN : ∀ V : E.EE.affineOpens, IsNoetherianRing Γ(E.EE, V) := fun V =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.isNoetherianRing_sections_of_finiteType E.s V E.lft
  have hTφ : φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E, 2) = min 1 ((2 : ℕ) : ℝ) := Set.mem_iInter.1 hφ.1.2 2
  have hIφ : ∀ M : ℕ, φ (E.I, M) = M := fun M => Set.mem_iInter.1 hφ.2 M
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ E.I = 0 := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.eq_of_forall_max_exp_eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _) le_rfl
    intro M
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hW, hIφ, max_eq_right (Real.exp_pos _).le]
  have hbot : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊥ = 0 :=
    le_antisymm (hI ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mono hW bot_le) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_nonneg _ _)
  have hT : Real.exp (-((2 : ℕ) : ℝ)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E) := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.max_idealNorm_exp_eq hW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.radiusIdeal E) 2
    rw [hTφ] at h
    have hlt : Real.exp (-((2 : ℕ) : ℝ)) < Real.exp (-min 1 ((2 : ℕ) : ℝ)) := by
      rw [Real.exp_lt_exp]; push_cast; norm_num
    by_contra hle
    rw [not_lt] at hle
    rw [max_eq_right hle] at h
    rw [h] at hlt
    exact lt_irrefl _ hlt
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ :=
    lt_of_lt_of_le (lt_trans (Real.exp_pos _) hT) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mono hW le_top)
  have htop : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ = 1 := by
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm_mul hW (⊤ : E.EE.IdealSheafData) ⊤
    have e : (⊤ : E.EE.IdealSheafData) * ⊤ = ⊤ := by
      show (1 : E.EE.IdealSheafData) * 1 = 1
      exact mul_one 1
    rw [e] at h
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ * (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.idealNorm φ ⊤ - 1) = 0 := by rw [mul_sub, ← h]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hpos.ne'
    · linarith
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_affine_valuation_representing hN hW htop hbot

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_valuation_realization : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AxiomaticCoordinatesRealized.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ideal_valuation_realization_of _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.valuation_recovery _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.affine_norm_realization

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ValuationRealization
