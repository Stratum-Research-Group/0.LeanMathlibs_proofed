import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

structure DefiningForms (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t) (c : ℕ) where
  d : ℕ
  P : Fin c → MvPolynomial (Fin (S.N + 1)) Λ
  hom : ∀ i, (P i).IsHomogeneous d
  nz : ∀ i, MvPolynomial.aeval S.s (P i) ≠ 0
  onX : ∀ i, ∀ x : S.e.η, (x : S.KY) ∈ formIdeal S.s d (P i) S.e.η → S.e.ρ x = 0
  gen : spanIn S.wY.R (⋃ i, formIdeal S.s d (P i) S.wY.R) = {x | x ∈ S.wY.R ∧ ¬ IsUnitIn S.e.η x}
  indep : ∀ a : Fin (S.N + 1), (∀ b, S.s b / S.s a ∈ S.wY.R) → ∀ l : Fin c → S.KY, (∀ k, l k ∈ S.wY.R) →
    (∑ k, l k * (MvPolynomial.aeval S.s (P k) / S.s a ^ d)) ∈
      spanIn S.wY.R {z | ∃ x ∈ nonUnitsIn S.wY.R, ∃ y ∈ nonUnitsIn S.wY.R, z = x * y} →
    ∀ k, l k ∈ nonUnitsIn S.wY.R

def DefiningForms.ideal {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {c : ℕ} (fd : DefiningForms S c) (i : Fin c) : IdealSheaf Λ S.KY := formIdeal S.s fd.d (fd.P i)

def IsInductionLevel {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} {c : ℕ} (fd : DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ) (H : BundledBoundaryVariety Λ p t j) (ym : EquivariantMapToProductAffineSpace S H)
    (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)) : Prop :=
  S.IsNhd C ∧
  Algebra.trdeg Λ H.K = S.N ∧ (∀ R ∈ H.F.X, IsStrictNormalCrossingsPrincipal (pullback H.F.X H.F.π) R) ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections H.F) ∧
  H.F.p = S.F.p ∧
  (∀ i : Fin c, i.val < j → ∀ x : ym.η, (x : S.KY) ∈ fd.ideal i ym.η → ym.ρ x = 0) ∧
  (∀ R ∈ H.F.X, ∀ i, ym.T i ∈ R ∧ H.F.π R = spanIn R {ym.T i ^ S.radiusExponent}) ∧
  (∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η, xm.ρ ⟨_, hy⟩ = XT.toLevelField j (S.e.ρ x)) ∧
  (∀ i, ∃ h : ym.T i ∈ xm.η, xm.ρ ⟨_, h⟩ = XT.torusCoordinates j i) ∧
  ∀ w₀ ∈ C, ∀ w' ∈ XT.lifts j w₀, ∃ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X ∧ PointOverResidue xm.η xm.ρ wH w' ∧
    ∃ R ∈ H.F.X, wH.IsCentredAt R

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsLocalDefiningForms : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t, ∃ c, Nonempty (DefiningForms S c)

def ExistsInitialLevel : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (XT : BlowupTorsorTower S),
  ∃ (H : BundledBoundaryVariety.{u} Λ p t 0) (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)), IsInductionLevel fd XT 0 H ym xm C

def ExistsNextFrameWithOrderBound : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ)
  (hj : j < c) (H : BundledBoundaryVariety.{u} Λ p t j) (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)),
  IsInductionLevel fd XT j H ym xm C →
  ∃ C' ⊆ C, S.IsNhd C' ∧ ∃ (Hp : BundledBoundaryVariety.{u} Λ p t (j + 1)) (_ : Algebra H.K Hp.K) (_ : IsScalarTower Λ H.K Hp.K)
    (Tp : Hp.K), IsRadiusTorsorFrame H.F H.F.X H.F.π unitIdeal S.radiusExponent Tp Hp.F ∧ RadiusTorsorHypotheses H.F H.F.X H.F.π unitIdeal ∧
    ∃ JJ : IdealSheaf Λ Hp.K, Hp.F.IsAdmissibleIdeal Hp.F.X JJ ∧ (∀ x ∈ normalizedBlowup Hp.F.X JJ, IsStrictNormalCrossingsPrincipal (pullback Hp.F.X Hp.F.π) x) ∧
      ∀ w₀ ∈ C', ∀ w' ∈ XT.lifts j w₀, ∀ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X → PointOverResidue xm.η xm.ρ wH w' →
        ∀ wHp : LocalSeminorm Λ Hp.K, wHp.R ∈ Hp.F.X → wHp.RestrictsTo wH → wHp.v Tp ^ S.radiusExponent = idealNorm S.F.X S.F.π w₀ →
          IsMonomialTimesVanishingParameter Hp (normalizedBlowup Hp.F.X JJ) (pullToExtension H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩))) wHp

def ExistsDivisorAtNextLevel : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ)
  (hj : j < c) (H : BundledBoundaryVariety.{u} Λ p t j) (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)),
  IsInductionLevel fd XT j H ym xm C → ∀ C' ⊆ C, S.IsNhd C' →
  ∀ (Hp : BundledBoundaryVariety.{u} Λ p t (j + 1)) [Algebra H.K Hp.K] [IsScalarTower Λ H.K Hp.K] (Tp : Hp.K),
    IsRadiusTorsorFrame H.F H.F.X H.F.π unitIdeal S.radiusExponent Tp Hp.F → RadiusTorsorHypotheses H.F H.F.X H.F.π unitIdeal →
    ∀ JJ : IdealSheaf Λ Hp.K, Hp.F.IsAdmissibleIdeal Hp.F.X JJ → (∀ x ∈ normalizedBlowup Hp.F.X JJ, IsStrictNormalCrossingsPrincipal (pullback Hp.F.X Hp.F.π) x) →
    (∀ w₀ ∈ C', ∀ w' ∈ XT.lifts j w₀, ∀ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X → PointOverResidue xm.η xm.ρ wH w' →
        ∀ wHp : LocalSeminorm Λ Hp.K, wHp.R ∈ Hp.F.X → wHp.RestrictsTo wH → wHp.v Tp ^ S.radiusExponent = idealNorm S.F.X S.F.π w₀ →
          IsMonomialTimesVanishingParameter Hp (normalizedBlowup Hp.F.X JJ) (pullToExtension H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩))) wHp) →
    ∃ (H' : BundledBoundaryVariety.{u} Λ p t (j + 1)) (ym' : EquivariantMapToProductAffineSpace S H') (xm' : TowerGenericPoint XT H'), IsInductionLevel fd XT (j + 1) H' ym' xm' C'

def TowerDescendsAtFullLevel : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (XT : BlowupTorsorTower S)
  (H : BundledBoundaryVariety.{u} Λ p t c) (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)),
  IsInductionLevel fd XT c H ym xm C → HasSncStructureContainingLifts XT C c

def PullbackFormIdealLowerBound : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (c : ℕ) (fd : DefiningForms S c) (XT : BlowupTorsorTower S) (j : ℕ)
  (hj : j < c) (H : BundledBoundaryVariety.{u} Λ p t j) (ym : EquivariantMapToProductAffineSpace S H) (xm : TowerGenericPoint XT H) (C : Set (LocalSeminorm Λ S.K)),
  IsInductionLevel fd XT j H ym xm C →
  IsCoherentIdeal H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩)) ∧
  H.F.G.IsHomogeneousIdeal H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩)) ∧
  (∀ R ∈ H.F.X, ∃ g, g ≠ 0 ∧ pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩) R = spanIn R {g}) ∧
  ∃ C' ⊆ C, S.IsNhd C' ∧ ∃ M' : ℕ, ∀ w₀ ∈ C', ∀ w' ∈ XT.lifts j w₀, ∀ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X →
    PointOverResidue xm.η xm.ρ wH w' → idealNorm H.F.X H.F.π wH = idealNorm S.F.X S.F.π w₀ ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderHypotheses p κ t H (pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩)) M' wH

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
