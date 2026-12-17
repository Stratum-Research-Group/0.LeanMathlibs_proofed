import Desingularization.SemistableReduction.InitialFrames.AdjoinPoints
import Desingularization.SemistableReduction.InitialFrames.FullHullExpansionNorm
import Desingularization.SemistableReduction.InitialFrames.PolynomialReduction
import Desingularization.SemistableReduction.InitialFrames.RestrictedSubstTaylor
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem norm_coeff_le_supN_aeval_substTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.FullHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, MemPointSpan L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y)
    (G : MvPolynomial (Fin s) E.Q) (I : Fin s →₀ ℕ) :
    ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval (fun l => substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩) G) :=
  TaylorSubstitutionReduction.norm_coeff_le_supNorm_aeval_substTaylor hJ Z hv y hyW hy hON G I

theorem algebraicIndependent_reduction_substTaylor [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.FullHull)
    (hv : ∀ r : ℝ, 0 < r → ∃ c ∈ L.K', ‖c‖ = r) {s : ℕ} (y : Fin s → E.Q)
    (hyW : ∀ l, MemPointSpan L Y.S.M (y l)) (hy : ∀ l, ‖y l‖ ≤ 1) (hON : MonomialsOrthonormal L y) :
    AlgebraicIndependent (Desingularization.NonarchimedeanAnalysis.NormResidueField E.Q) (fun l => reduction (substTaylor Z ⟨y l, mem_completedField_of_memPointSpan Y (hyW l)⟩)) :=
  Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies.TaylorSubstitutionReduction.algebraicIndependent_reduction_substTaylor hJ Z hv y hyW hy hON
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
