import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

structure RegularLogChart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra (groundValuationRing k (normValuation Ω)) Ω
  aff : ∃ B : Subalgebra (groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) K B ∧ (R : Set Ω) = localizationAtCenter (normValuation Ω) B
  x_mem : ∀ i, x i ∈ R ∧ x i ≠ 0 ∧ ‖x i‖ < 1
  y_mem : ∀ j, y j ∈ R ∧ ‖y j‖ < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, ‖f‖ < 1 → MemIdealSpan R (Sum.elim x y) f
  resIndep : ResiduesAlgebraicIndependent k (normValuation Ω) W
  res_sep : ResidueSeparableOver (normValuation Ω) R W
  dim_eq : ((r + c + s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K

variable {K : IntermediateField k Ω}
abbrev RegularLogChart.CoordIndex (σ : RegularLogChart K) : Type := Fin σ.r ⊕ Fin σ.c ⊕ Fin σ.s
def RegularLogChart.coord (σ : RegularLogChart K) : σ.CoordIndex → Ω := Sum.elim σ.x (Sum.elim σ.y σ.W)
def RegularLogChart.shiftScale (σ : RegularLogChart K) : σ.CoordIndex → Ω := Sum.elim σ.x fun _ => 1

structure CoordinateShift (K : IntermediateField k Ω) where
  σ : RegularLogChart K
  l : σ.CoordIndex
  τ : K →ₐ[k] PowerSeries K
  id0 : ∀ f, PowerSeries.constantCoeff (τ f) = f
  expansion_coord_eq : ∀ i (f n : K), (f : Ω) = σ.coord i → (n : Ω) = σ.shiftScale i →
    τ f = PowerSeries.C f + (if i = l then PowerSeries.C n * PowerSeries.X else 0)
  cap : ℝ
  cap_pos : 0 < cap
  cap_lt : cap < 1

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
