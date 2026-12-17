import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityIsometry
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ}

theorem state_hasNormDetectingFibers [Fact p.Prime] [CharP k p] (hConj : StateConjugateTriangular k p) (hBC : StateBaseChangeExists k p) (hLC : TaylorDataConjugate k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (ι : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ) (hj : j ≤ n)
    (S : TangentModelData p ι t j) (κ : QuotientKind) (w β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hv : ∀ g, ‖ι g‖ = v g) (hF : ValuedPBasisFrame k p v G t s e')
    (hsj : s ≤ j) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hJ : S.HasNormDetectingFibers) (hsm : CardLtResidueField (Set.range ι)) (hH3 : HasFiberCloseToConstant k p S s e')
    (hst : IsQuotientCoordinates S hj κ w β) (E : BigIsometricExtension k P) (L : FieldTower S hj w E) (Y : TaylorData L) : Y.S.HasNormDetectingFibers := by
  obtain ⟨g, hg, hgη⟩ := hLC K P v G ι n t s e' j hj S κ w β hv hF hsj hP hJ hsm hH3 hst E L Y
  obtain ⟨S1, hS1, hJ1⟩ := hBC K P v G ι hF.vff hF.thick hv hsm n t j S E hP
  have hsmall := Desingularization.LogResolution.FiberSystems.ResidueFieldCardIsometry.cardLtResidueField_range_comp_of_isometry ι E.i E.iso hsm
  obtain ⟨τ, σ, -, -, -, -, hJJ, -⟩ := hConj K E.Q (E.i.comp ι) L.η n t j hj S1 Y.S g E.big
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hF) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) (Y.M_eq.trans hS1.1.symm) hg
    (fun h => hgη h) hsmall
  exact hJJ (hJ1 hJ)

end
end Desingularization.LogResolution.DeckTransformations.BlockNormsOnFibers
