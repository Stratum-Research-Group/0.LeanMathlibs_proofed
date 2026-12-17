import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
section

open NNReal

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularAscendsAlongEtale : Prop := ∀ (R A : Type u) [CommRing R] [CommRing A] (f : R →+* A), f.FormallyEtale → f.EssFiniteType →
  IsRegularRing R → IsRegularRing A

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MvPolynomialIsRegular : Prop := ∀ (R : Type u) [CommRing R] [IsRegularRing R] (n : ℕ), IsRegularRing (MvPolynomial (Fin n) R)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularOfChartRegular : Prop := ∀ (p : ℕ) [Fact p.Prime] {n nB l : ℕ} {S SB S₁ : Type u} [CommRing S] [CommRing SB]
  [CommRing S₁] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (CB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart nB SB) (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.BaseChartLift p CB l C) (N : ℕ) (G : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.EtaleDeformationData p B N S₁),
  (∀ (q : Ideal S) [q.IsPrime], C.equation p ∈ q → algebraMap S (Localization.AtPrime q) (C.equation p) ≠ 0) →
  (∀ (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime], IsRegularLocalRing (Localization.AtPrime u)) →
  ∀ (u : Ideal (S ⧸ Ideal.span {C.equation p})) [u.IsPrime],
    IsRegularLocalRing (Localization.AtPrime (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.zeroSectionQuotient G)))

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRegularityDefs
