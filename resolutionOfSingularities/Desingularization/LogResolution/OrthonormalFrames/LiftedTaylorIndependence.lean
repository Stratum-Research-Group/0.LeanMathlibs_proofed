import Desingularization.LogResolution.OrthonormalFrames.AdjoinImageIntegrality
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalExpansionNormBound
import Desingularization.LogResolution.OrthonormalFrames.Reduction
import Desingularization.LogResolution.OrthonormalFrames.LiftedTaylorEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MaximalIsometricGraph

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem norm_coeff_le_supNorm_aeval_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y)
    (G : MvPolynomial (Fin s) E.Q) (I : Fin s →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩) G) :=
  Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.LiftedTaylor.norm_coeff_le_supNorm_aeval_liftedTaylor hJ Z hv y hyW hy hON G I

theorem algebraicIndependent_reduction_liftedTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, InSpanOfImage L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (liftedTaylor Z ⟨y l, mem_completeField_of_inSpanOfImage Y (hyW l)⟩)) :=
  Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies.LiftedTaylor.algebraicIndependent_reduction_liftedTaylor hJ Z hv y hyW hy hON
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
