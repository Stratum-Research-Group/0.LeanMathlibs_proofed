import Desingularization.LogResolution.FFiniteResolution.GroundChange.PolydiscHull
import Desingularization.LogResolution.FFiniteResolution.GroundChange.FiberSubConstant
import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.UniformizationStates.TangentModels
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ThickLocalUniformization

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def FiberSystemCloseToConstantAtFlowStartOfWound : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j _hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound →
  ∀ (W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y) (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (l : Fin n ⊕ Fin 1 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z.E.Q),
    Desingularization.LogResolution.ArtinSchreierFlows.IsGoodFiberSystem W y Ψ → Z.IsLiftToFiber (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h)) l →
    FiberSystemCloseToConstant t j Y.sF Y.eF (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))

def FiberCloseToConstantOfRelativePBasis : Prop := Desingularization.LogResolution.DeckTransformations.ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ v} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
  (hj : j ≤ n) (S : TangentModelData p η t j) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
  Desingularization.LogResolution.AlgClosedValuedFields.ValuedPBasisFrame k p v G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  Desingularization.LogResolution.FiberSystems.IsRelativePBasis (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y → Desingularization.LogResolution.FiberSystems.IsFiberSystem (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y η Ψ → FiberSystemCloseToConstant t j s e' η Ψ →
  Desingularization.LogResolution.AlgClosedValuedFields.HasFiberCloseToConstant k p S s e'

def ExistsLeafAnchor : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Δ.IsWound → ∀ (W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y) (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W),
  ∃ an : Desingularization.LogResolution.DeckTransformations.GroundFieldApproximation p (Z.E.i.comp η).toRingHom Z.κ.fieldRange, an.kst = Y.T.an.kst ∧
    (∀ (c : K) (hc : c ∈ an.kst) (hc' : c ∈ Y.T.an.kst),
      ((an.al ⟨c, hc⟩ : Z.κ.fieldRange) : Z.E.Q) = Z.κ (Y.T.an.al ⟨c, hc'⟩)) ∧
    ∀ i, ∃ m : Fin n, (m : ℕ) < j ∧ (an.s0 i : K) = t m

def FlowMovesApproxHomBounded : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound → ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y,
    ∃ ρ₃ : ℝ, ρ₃ < 1 ∧ ∀ (c : Y.T.an.kst) (m : ℕ), 0 < m → ‖PowerSeries.coeff m (W.ψ (Y.T.an.al c))‖ ≤ ρ₃

def NormSlopeLtOneOfRemovedCoord : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound → ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y,
    max j Y.sF ≤ j → j < Y.sF + Y.eF → ‖((W.lam : Y.T.K') : P)‖ < 1

def LastCoordMemExactBasis : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  Y.sF ≤ j → j < Y.sF + Y.eF → ∃ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj

def FiberSystemEqSubstRestrictToFiber : Prop := Desingularization.LogResolution.DeckTransformations.ForallSmallIsometricPoint k p fun {K P _ _ _ _ _ v} G η => ∀ (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
  (hj : j ≤ n) (S : TangentModelData p η t j) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P),
  Desingularization.LogResolution.AlgClosedValuedFields.ValuedPBasisFrame k p v G t s e' → s ≤ j → Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
  Desingularization.LogResolution.FiberSystems.IsRelativePBasis (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y → Desingularization.LogResolution.FiberSystems.IsFiberSystem (Desingularization.LogResolution.DeckTransformations.baseSubfield k t j) y η Ψ →
  ∃ c : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P, (∀ l, CoeffNormLeOne (c l) ∧ constantCoeff (c l) = 0) ∧
    (∀ f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → Desingularization.NonarchimedeanAnalysis.supNorm (subst c f) = Desingularization.NonarchimedeanAnalysis.supNorm f) ∧
    ∀ h : S.M, Ψ (h : K) = subst c (restrictToFiber (j := j) (S.Φ h))

def FlatLevelOrthonormalOverUnitBall : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y => Y.T.toUltrametricSetting.OrthonormalOverUnitBall

def FlowMovingBasisUniformlyBounded : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (F : Desingularization.LogResolution.DeckTransformations.OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : Desingularization.LogResolution.DeckTransformations.FrobeniusFiniteFrameDatum F), Y.T.toUltrametricSetting.OrthonormalOverUnitBall → Δ.IsWound → ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y,
    (∃ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj) → ∀ b, ∃ r : ℝ, r < 1 ∧ ∀ m : ℕ, 0 < m →
      ‖PowerSeries.coeff m (W.ψ (Y.T.an.al (Y.T.an.ss b)))‖ ≤ r

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
