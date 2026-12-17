import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ValuedPointOfDvrLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformationsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMapsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductionsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLiftsSupplement
section

open NNReal

universe u w w'

section
variable (p : ℕ) [Fact p.Prime]
variable {n nB l : ℕ} {S : Type w} [CommRing S] {SB : Type w'} [CommRing SB]

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MovesRespectEquivalence (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (N : ℕ) {l : ℕ} (j₁ j₂ jβ₁ jβ₂ : SB →+* WittVector p O) (τ₁ τ₂ β : Fin nB → O)
    (g₁ g₂ : Fin l → WittVector p O),
    1 ≤ N → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j₁ τ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V CB j₂ τ₂ → (∀ i, V.v (β i) ≤ 1) →
    (∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₁ a = WittVector.teichmuller p c * w) →
    (∀ a, ∃ (c : O) (w : WittVector p O), IsUnit w ∧ g₂ a = WittVector.teichmuller p c * w) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N j₁ j₂ g₁ g₂ (V.v (∏ i, τ₁ i ^ CB.α i)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j₁ β jβ₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift V CB N j₂ β jβ₂ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jβ₁ (CB.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jβ₂ (CB.equation p)) → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear V CB N jβ₁ jβ₂ g₁ g₂ (V.v (∏ i, τ₁ i ^ CB.α i))

variable {n nB l r' : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.AdditiveReductionOfRigid (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions V n S → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftAdditive V nB SB → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MovesRespectEquivalence V nB SB → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift V nB SB →
    ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (N : ℕ) (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB), 1 ≤ N →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.IsMonomialBaseLift B → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FixesUnusedVars τL → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsRigidOverBase V B N → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TransportsPoints V B N τL → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.AdditivityModReduction V τL

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PointsOfNaturalOfBaseInvariant (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n nB l r' : ℕ) (S : Type w) [CommRing S] (SB : Type w') [CommRing SB] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (N : ℕ) (S₁ : Type w) [CommRing S₁]
    (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.DeformationData p B N S₁) (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB), 1 ≤ N → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsTorsorMapOfDeformation G τL → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FixesTorsorCoordsAndBase B τL → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LiftsPoints V G → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TransportsPoints V B N τL

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.IdentityPrinciple (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V → ∀ (C : Type w) [CommRing C] [IsDomain C] [Algebra (ZMod p) C] [Algebra.EssFiniteType (ZMod p) C]
    {ι : Type} [Fintype ι] (x : ι → C) (α : ι → ℕ), (∀ i, Prime (x i) ∨ IsUnit (x i)) → (∏ i, x i ^ α i) ≠ 0 →
    ∀ (A' : Type w') [CommRing A'] (g₁ g₂ : A' →+* C ⧸ Ideal.span {∏ i, x i ^ α i}),
      (∀ φ : C →+* O, φ (∏ i, x i ^ α i) ≠ 0 → V.v (φ (∏ i, x i ^ α i)) < 1 → ∀ (a : A') (c₁ c₂ : C),
        Ideal.Quotient.mk _ c₁ = g₁ a → Ideal.Quotient.mk _ c₂ = g₂ a → φ c₁ - φ c₂ ∈ Ideal.span {φ (∏ i, x i ^ α i)}) →
      g₁ = g₂

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.AdditiveRingOfReduction (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n nB r' : ℕ) (S : Type w) [CommRing S] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V → ∀ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S), IsDomain (S ⧸ Ideal.span {(p : S)}) →
    (∀ i ∈ C.xs, IsDomain (S ⧸ Ideal.span {(p : S), C.coord i})) →
    ∀ τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.AdditivityModReduction V τL → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.AdditivityRing τL
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLiftsSupplement
