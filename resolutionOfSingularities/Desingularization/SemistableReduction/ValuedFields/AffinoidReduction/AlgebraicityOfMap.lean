import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.WeightedAlgebra
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.NormLowerBound
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.OrthonormalReduction
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RestrictedEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics.MaximalImmediateExtension

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem le_of_monotone [Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, IsOfWeight L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : IntegersOfCompositum L y)
    (G : MvPolynomial (Fin s) E.Q) (I : Fin s →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval (fun l => theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩) G) :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction.RestrictedIntegrality.le_of_monotone hJ Z hv y hyW hy hON G I

theorem isAlgebraic_of_map [Fact p.Prime] [CharP k p] (hJ : Y.IdealHull) (Z : Y.BaseHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, IsOfWeight L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : IntegersOfCompositum L y) :
    AlgebraicIndependent (residue E.Q) (fun l => reduction (theta Z ⟨y l, mem_of_mem_subfield Y (hyW l)⟩)) :=
  Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction.RestrictedIntegrality.isAlgebraic_of_map hJ Z hv y hyW hy hON
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
