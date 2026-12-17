import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeTorsorLogRegular
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

def ForallFrobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (P : (m : ℕ) → (Fin m → Λ) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (ee m : ℕ) (sb : Fin ee → Λ)
    (t : Fin m → Λ) (ph : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb t ph → ¬ IsUnit (p : Λ) → P m t

variable (Λ : Type u) [CommRing Λ] {mt : ℕ} (t : Fin mt → Λ)

def MonomialBlowupsExtendOnTorsor : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (Fp : EquivariantBoundaryVariety Λ K' (j + 1)) (J1 : IdealSheaf Λ K') (O : PointSpace Λ K')
  (a b : IdealSheaf Λ K'),
  F.IsBlowupModel W → IsOpenSubspace Vt W → Vt.Nonempty → F.G.IsCoveredByHomogeneousCharts Vt → (∀ R ∈ Vt, IsLogRegularPrincipal (pullback F.X F.π) R) → 0 < r →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F Vt Nn Dd → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F Vt Nn Dd r T Fp →
  IsCoherentIdeal Fp.X J1 → Fp.G.IsHomogeneousIdeal Fp.X J1 → (∀ R' ∈ Fp.X, IsMonomialIdealAt Fp.π J1 R') →
  IsOpenSubspace O (normalizedBlowup Fp.X J1) → O.Nonempty → Fp.G.IsCoveredByHomogeneousCharts O → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.IsInvariantMonomialIdealOn Fp O a →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.NumeratorDenominatorIdeals.IsInvariantMonomialIdealOn Fp (normalizedBlowup O a) b →
  ∃ mp : IdealSheaf Λ K', IsCoherentIdeal Fp.X mp ∧ Fp.G.IsHomogeneousIdeal Fp.X mp ∧ (∀ R' ∈ Fp.X, IsMonomialIdealAt Fp.π mp R') ∧
    IsOpenSubspace (normalizedBlowup (normalizedBlowup O a) b) (normalizedBlowup Fp.X mp) ∧ Fp.G.IsCoveredByHomogeneousCharts (normalizedBlowup (normalizedBlowup O a) b)

def ExistsTorsorMonomialBlowupOfCube : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (μ : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (I : IdealSheaf Λ K) (U : PointSpace Λ K) (m : RationalPowerRatio F) (mm0 mm : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame F 1 μ F' → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsRegularInvariantOpenOfModel F I U →
  (∀ R ∈ U, (∃ m₁ ∈ boundaryMonoid (pullback F.X F.π) R, pullback F.X (idealPow m.num.J m.den.D) R = spanIn R {m₁}) ∧
    ∃ m₂ ∈ boundaryMonoid (pullback F.X F.π) R, pullback F.X (idealPow m.den.J m.num.D) R = spanIn R {m₂}) →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsInvariantMonomialIdeal F' (cube U (pullback F.X F.π) 1 μ) mm0 →
  (∀ R' ∈ normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0, IsPrincipalAt (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.levelIdeal F m μ) R' ∧ IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R') →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsInvariantMonomialIdeal F' (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm →
  ∃ (m0 : IdealSheaf Λ K) (W : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K), Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal.IsInvariantMonomialIdeal F U m0 ∧ F.IsBlowupModel W ∧ IsOpenSubspace (normalizedBlowup U m0) W ∧
    (normalizedBlowup U m0).Nonempty ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup U m0) ∧ (∀ R ∈ normalizedBlowup U m0, IsLogRegularPrincipal (pullback F.X F.π) R) ∧
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F (normalizedBlowup U m0) Nn Dd ∧
    ∀ Fp : EquivariantBoundaryVariety Λ K' (j + 1), Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F (normalizedBlowup U m0) Nn Dd (m.num.D * m.den.D) μ Fp →
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.unitLocus F (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) m μ).Nonempty →
      ∃ (mp : IdealSheaf Λ K') (Vp : PointSpace Λ K'), IsCoherentIdeal Fp.X mp ∧ Fp.G.IsHomogeneousIdeal Fp.X mp ∧
        (∀ R' ∈ Fp.X, IsMonomialIdealAt Fp.π mp R') ∧ IsOpenSubspace Vp (normalizedBlowup Fp.X mp) ∧ Vp.Nonempty ∧ Fp.G.IsCoveredByHomogeneousCharts Vp ∧
        Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.unitLocus F (normalizedBlowup (normalizedBlowup (cube U (pullback F.X F.π) 1 μ) mm0) mm) m μ ⊆ Vp

def ExistsLiftsWithEqualIdealNorms : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (mp : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp → ∀ J' : IdealSheaf Λ K', F'.IsAdmissibleIdeal (normalizedBlowup F'.X mp) J' →
  (∀ R' ∈ normalizedBlowup F'.X mp, IsMonomialIdealAt (pullback F'.X F'.π) J' R') →
  ∀ w ∈ F.normSphere ∩ F.tube Vt, ∀ u ∈ F.normSphere ∩ F.tube Vt,
  (∀ R ∈ Vt, w.IsCentredAt R → ∃ R₁ ∈ Vt, u.IsCentredAt R₁ ∧ R ≤ R₁) →
  (∀ R ∈ Vt, w.IsCentredAt R → ∀ m ∈ boundaryMonoid (pullback F.X F.π) R, u.v m = w.v m) →
  ∃ w' ∈ F'.tube F'.X, ∃ u' ∈ F'.tube F'.X, w'.RestrictsTo w ∧ u'.RestrictsTo u ∧
    idealNorm F'.X mp u' = idealNorm F'.X mp w' ∧ idealNorm (normalizedBlowup F'.X mp) J' u' = idealNorm (normalizedBlowup F'.X mp) J' w'

def MonomialNormDescendsFromSliceTorsor : Prop := ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K']
  [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : EquivariantBoundaryVariety Λ K j), BoundaryContainsParameters F t →
  ∀ (W Vt : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (mp : IdealSheaf Λ K'),
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp → ∀ (J' : IdealSheaf Λ K') (Jbar : IdealSheaf Λ K) (d : ℕ),
  F'.IsAdmissibleIdeal (normalizedBlowup F'.X mp) J' → (∀ R' ∈ normalizedBlowup F'.X mp, IsMonomialIdealAt (pullback F'.X F'.π) J' R') → F.IsAdmissibleIdeal Vt Jbar →
  (∀ w ∈ F.tube Vt, ∃ w' ∈ F'.tube F'.X, w'.RestrictsTo w) →
  (∀ w' ∈ F'.tube F'.X, ∀ w, w'.RestrictsTo w →
    idealNorm Vt Jbar w = (idealNorm F'.X mp w' ^ d * idealNorm (normalizedBlowup F'.X mp) J' w') ^ r) →
  ∀ R ∈ Vt, ∃ (A : PointSpace Λ K) (m : IdealSheaf Λ K), IsOpenSubspace A Vt ∧ R ∈ A ∧ IsCoherentIdeal A m ∧
    (∀ R₁ ∈ A, IsMonomialIdealAt (pullback F.X F.π) m R₁) ∧ ∀ w ∈ F.tube A, idealNorm A Jbar w = idealNorm A m w

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
