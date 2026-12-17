import Desingularization.SemistableReduction.OrthonormalFrames.FieldTower
import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {p : ℕ}

theorem state_hasNormPreservingFiberCoords_of_isQuotientCoordinates (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataPointConjugate k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (S : PowerSeriesModel p ι t j)
    (κ : DiscQuotientKind) (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hv : ∀ g, ‖ι g‖ = v g) (hF : StateFrame k p v t s) (hsj : s ≤ j)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hJ : S.HasFiberRestrictionCoordsBoundingCoeffs) (hst : IsQuotientCoordinates S hj κ w β)
    (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) : Y.S.HasFiberRestrictionCoordsBoundingCoeffs := by
  obtain ⟨g, hg, hgη⟩ := hLC K P v ι n t s j hj S κ w β hv hF hsj hP hJ hst E L Y
  obtain ⟨S1, hS1, hJ1⟩ := hBC K P v ι hF.vff hF.thick hv n t j S E hP
  obtain ⟨τ, σ, -, -, -, -, hJJ, -⟩ := hConj K E.Q (E.i.comp ι) L.η n t j hj S1 Y.S g E.big hF.vff.1 hF.sep
    (Y.M_eq.trans hS1.1.symm) hg (fun h => hgη h)
  exact hJJ (hJ1 hJ)

end
end Desingularization.SemistableReduction.AffinoidFrames.FiberNorms
