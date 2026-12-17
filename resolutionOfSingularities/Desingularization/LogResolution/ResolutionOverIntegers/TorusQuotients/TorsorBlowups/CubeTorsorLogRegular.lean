import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.NumeratorDenominatorPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u
namespace NumeratorDenominatorIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

variable (k : Type u) [CommRing k]

def IsInvariantMonomialIdealOn {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K)
    (a : IdealSheaf k K) : Prop :=
  IsCoherentIdeal V a ∧ F.G.IsHomogeneousIdeal V a ∧ ∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) a R

def UnitLocusSubsetBlowupOfTorsorBlowup : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (μ : K')
  (F' : EquivariantBoundaryVariety k K' (j + 1)) (I : IdealSheaf k K) (U : PointSpace k K) (m : RationalPowerRatio F) (mm0 mm : IdealSheaf k K') (W : PointSpace k K),
  IsCubeFrame F 1 μ F' → InvariantMonomialIdeal.IsRegularInvariantOpenOfModel F I U → HasMonomialGeneratorsNumDen F U m →
  InvariantMonomialIdeal.IsInvariantMonomialIdeal F' (cube U (pullback F.X F.π) 1 μ) mm0 →
  (∀ R' ∈ normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0, IsPrincipalAt (Slices.levelIdeal F m μ) R' ∧ IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R') →
  InvariantMonomialIdeal.IsInvariantMonomialIdeal F' (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm →
  InvariantMonomialIdeal.IsInvariantMonomialIdeal F U (numPowAddDenPowIdeal F m) → F.IsBlowupModel W → IsOpenSubspace (normalizedBlowup U (numPowAddDenPowIdeal F m)) W → (normalizedBlowup U (numPowAddDenPowIdeal F m)).Nonempty →
  F.G.IsCoveredByHomogeneousCharts (normalizedBlowup U (numPowAddDenPowIdeal F m)) → (∀ R ∈ normalizedBlowup U (numPowAddDenPowIdeal F m), IsLogRegularPrincipal (pullback F.X F.π) R) →
  RadiusTorsorHypotheses F (normalizedBlowup U (numPowAddDenPowIdeal F m)) (pullback U (numPowIdeal F m)) (pullback U (numPowAddDenPowIdeal F m)) →
  ∀ Fp : EquivariantBoundaryVariety k K' (j + 1),
    IsRadiusTorsorFrame F (normalizedBlowup U (numPowAddDenPowIdeal F m)) (pullback U (numPowIdeal F m)) (pullback U (numPowAddDenPowIdeal F m)) (m.num.D * m.den.D) μ Fp →
    (Slices.unitLocus F (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) m μ).Nonempty →
    ∃ (J1 : IdealSheaf k K') (O : PointSpace k K') (a b : IdealSheaf k K'),
      IsCoherentIdeal Fp.X J1 ∧ Fp.G.IsHomogeneousIdeal Fp.X J1 ∧ (∀ R' ∈ Fp.X, IsMonomialIdealAt Fp.π J1 R') ∧
      IsOpenSubspace O (normalizedBlowup Fp.X J1) ∧ Fp.G.IsCoveredByHomogeneousCharts O ∧ IsInvariantMonomialIdealOn Fp O a ∧ IsInvariantMonomialIdealOn Fp (normalizedBlowup O a) b ∧
      Slices.unitLocus F (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) m μ ⊆ normalizedBlowup (normalizedBlowup O a) b

end NumeratorDenominatorIdeals

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
