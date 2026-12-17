import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialDescent
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isTranslationBy_of_isExtensionFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {q : K → MvPowerSeries σ K} {q' : PowerSeriesHom vk K' σ}
    (hq : IsExtensionFixing i v q q') {x : σ → K} {ε : σ → Bool} (ht : IsTranslationBy q x ε X 1) :
    IsTranslationBy q' (fun a => i (x a)) ε X 1 := by
  intro a
  rw [isExtensionFixing_apply_eq_map hq, ht a]
  split_ifs <;> simp [map_mul, map_add]

theorem coeff_rescaleBy_apply_of_isExtensionFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom vk K' σ}
    (hτ : IsExtensionFixing i v τ τ') (h f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleBy (fun _ => i h) τ' (i f)) = i (coeff d (rescaleBy (fun _ => h) τ f)) := by
  simp only [rescaleBy, coeff_rescale_const, hτ.1 f d, map_mul, map_pow]

theorem mapsCoeffsInto_rescaleBy_map_of_isExtensionFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom vk K' σ}
    (hτ : IsExtensionFixing i v τ τ') {h : K} {R : Subalgebra vk.integer K} (hk : MapsCoeffsInto (rescaleBy (fun _ => h) τ) (R : Set K)) :
    MapsCoeffsInto (rescaleBy (fun _ => i h) τ') ((R.map (i.restrictScalars vk.integer) : Subalgebra vk.integer K') : Set K') := by
  intro f hf d
  obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
  rw [AlgHom.restrictScalars_apply, coeff_rescaleBy_apply_of_isExtensionFixing hτ]
  exact Subalgebra.mem_map.2 ⟨_, hk g hg d, rfl⟩

theorem scalesByUnit_rescaleBy_map_of_isExtensionFixing {σ ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom vk K' σ}
    (hτ : IsExtensionFixing i v τ τ') {h m : K} {R : Subalgebra vk.integer K} (hs : ScalesByUnit (R : Set K) (rescaleBy (fun _ => h) τ) m) :
    ScalesByUnit ((R.map (i.restrictScalars vk.integer) : Subalgebra vk.integer K') : Set K') (rescaleBy (fun _ => i h) τ') (i m) := by
  obtain ⟨U, hU, hU0, he⟩ := hs
  refine ⟨MvPowerSeries.map (i : K →+* K') U, fun d => ?_, ?_, ?_⟩
  · rw [coeff_map]; exact Subalgebra.mem_map.2 ⟨_, hU d, rfl⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hU0, map_one]
  · ext d
    have h1 : i (coeff d (rescaleBy (fun _ => h) τ m)) = i (coeff d (C m * U)) := by rw [he]
    rw [coeff_rescaleBy_apply_of_isExtensionFixing hτ, h1, coeff_C_mul, coeff_C_mul, map_mul, coeff_map]; rfl

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
