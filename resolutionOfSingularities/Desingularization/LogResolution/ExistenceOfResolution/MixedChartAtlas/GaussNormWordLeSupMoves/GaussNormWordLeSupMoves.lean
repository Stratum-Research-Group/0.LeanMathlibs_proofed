import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormWordLeSupMoves.GaussNormWordLeSupMoves
open MvPowerSeries

universe u

section

variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormWordLeSupMoves.coeff_double {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (_root_.Desingularization.SemistableReduction.BallPresentations.compExpand τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GaussNormWordLeSupMoves.GaussNormWordLeSupMoves
