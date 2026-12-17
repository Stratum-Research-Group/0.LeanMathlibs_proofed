import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniversalValuedField.UniversalValuedField
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AnalyticFrames.Polydiscs

abbrev FinPowerSeries (j : ℕ) (P : Type u) := MvPowerSeries (Fin j) P

structure GaussField (p j : ℕ) (P : Type u) [NormedField P] where
  O : Subalgebra P (FinPowerSeries j P)
  O_eq : ∀ f, f ∈ O ↔ IsBoundedCoeffs f
  E : Type u
  [instNormedFieldCarrier : NormedField E]
  [um : IsUltrametricDist E]
  [cs : CompleteSpace E]
  ψ : O →+* E
  iso : ∀ f : O, ‖ψ f‖ = supNorm (f : FinPowerSeries j P)
  dense : ∀ (x : E) (ε : ℝ), 0 < ε → ∃ a b : O, ‖x - ψ a / ψ b‖ < ε
  u : Fin j → O
  u_eq : ∀ m, (u m : FinPowerSeries j P) = X m
  opb : IsOrthonormalPBasis p fun m => ψ (u m)
  taylor : E →+* FinPowerSeries j E
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_coordinate : ∀ m, taylor (ψ (u m)) = C (ψ (u m)) + X m
  norm_coeff_taylor_le : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
attribute [instance] GaussField.instNormedFieldCarrier GaussField.um GaussField.cs

end Desingularization.SemistableReduction.TerminalPresentations.AnalyticFrames.Polydiscs
