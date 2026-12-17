import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MinimalCenterExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}

section
variable {σ σ' : Type} (e : σ ≃ σ')

theorem coeff_rename_equiv (F : MvPowerSeries σ K') (d : σ' →₀ ℕ) :
    coeff d (rename e F) = coeff (Finsupp.equivMapDomain e.symm d) F := by
  have hd : d = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm d) := by
    ext j
    obtain ⟨a, rfl⟩ := e.surjective j
    rw [show e a = e.toEmbedding a from rfl, Finsupp.embDomain_apply_self]
    simp
  conv_lhs => rw [hd]
  exact coeff_embDomain_rename e.toEmbedding F _

theorem hasCoeffsIn_rename_iff (S : Set K') (F : MvPowerSeries σ K') : HasCoeffsIn S (rename e F) ↔ HasCoeffsIn S F := by
  constructor
  · intro h d
    have := h (Finsupp.equivMapDomain e d)
    rwa [coeff_rename_equiv, ← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm,
      Finsupp.equivMapDomain_refl] at this
  · intro h d
    rw [coeff_rename_equiv]
    exact h _

theorem constantCoeff_rename_equiv (F : MvPowerSeries σ K') : constantCoeff (rename e F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rename_equiv, ← coeff_zero_eq_constantCoeff_apply]
  congr 1

theorem rename_symm_rename (F : MvPowerSeries σ K') : rename e.symm (rename e F) = F := by
  show (renameEquiv K' e).symm (renameEquiv K' e F) = F
  exact AlgEquiv.symm_apply_apply _ _

end

noncomputable def renameUnitFinOne : MvPowerSeries Unit K' →ₐ[k] MvPowerSeries (Fin 1) K' :=
  (rename (R := K') (finOneEquiv.symm : Unit → Fin 1)).restrictScalars k

theorem renameUnitFinOne_apply (F : MvPowerSeries Unit K') : renameUnitFinOne (k := k) F = rename (finOneEquiv.symm : Unit → Fin 1) F := rfl

noncomputable def compRenameFinOne (τ' : PowerSeriesHom vk K' Unit) : PowerSeriesHom vk K' (Fin 1) := renameUnitFinOne.comp τ'

theorem compRenameFinOne_apply (τ' : PowerSeriesHom vk K' Unit) (f : K') : compRenameFinOne τ' f = rename (finOneEquiv.symm : Unit → Fin 1) (τ' f) := rfl

theorem coeff_compRenameFinOne (τ' : PowerSeriesHom vk K' Unit) (f : K') (d : Fin 1 →₀ ℕ) :
    coeff d (compRenameFinOne τ' f) = coeff (Finsupp.equivMapDomain finOneEquiv d) (τ' f) := by
  rw [compRenameFinOne_apply, coeff_rename_equiv, Equiv.symm_symm]

theorem compRenameFinOne_eq_C (τ' : PowerSeriesHom vk K' Unit) {x : K'} (h : τ' x = C x) : compRenameFinOne τ' x = C x := by
  rw [compRenameFinOne_apply, h, rename_C]

theorem compRenameFinOne_eq_C_mul_one_add_X (τ' : PowerSeriesHom vk K' Unit) {x : K'} (h : τ' x = C x * (1 + X ())) : compRenameFinOne τ' x = C x * (1 + X 0) := by
  rw [compRenameFinOne_apply, h, map_mul, map_add, map_one, rename_C, rename_X]
  rfl

theorem mapsCoeffsInto_compRenameFinOne_iff (τ' : PowerSeriesHom vk K' Unit) (R : Subalgebra vk.integer K') : MapsCoeffsInto (compRenameFinOne τ') R ↔ MapsCoeffsInto τ' R := by
  unfold MapsCoeffsInto
  simp only [compRenameFinOne_apply, hasCoeffsIn_rename_iff]

theorem scalesByUnit_compRenameFinOne_iff (τ' : PowerSeriesHom vk K' Unit) (R : Subalgebra vk.integer K') (m : K') :
    ScalesByUnit R (compRenameFinOne τ') m ↔ ScalesByUnit R τ' m := by
  constructor
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv u, (hasCoeffsIn_rename_iff _ _ _).2 hu, by rw [constantCoeff_rename_equiv, hu1], ?_⟩
    have := congrArg (rename (R := K') finOneEquiv) he
    rw [compRenameFinOne_apply, map_mul, rename_C] at this
    rw [← this]
    exact (rename_symm_rename finOneEquiv.symm (τ' m)).symm
  · rintro ⟨u, hu, hu1, he⟩
    refine ⟨rename finOneEquiv.symm u, (hasCoeffsIn_rename_iff _ _ _).2 hu, by rw [constantCoeff_rename_equiv, hu1], ?_⟩
    rw [compRenameFinOne_apply, he, map_mul, rename_C]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.LocalizationUnitNorm
