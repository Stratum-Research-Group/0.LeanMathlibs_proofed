import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DescentAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealLevelPullback
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PreimageInNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LevelFramePullback
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PreimageLyingUnder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.pullback_boundaryIdeal_eq_span_succ [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κW : Type u} [Field κW] [CharP κW p] {redW : Λ →+* κW} {sW : Fin e → Λ} {φW : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κW redW sW t φW) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S) {k : ℕ}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t (k + 1)) (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H)
    (hT : ∀ R ∈ H.F.X, ∀ i, ym.T i ∈ R ∧ H.F.π R = spanIn R {ym.T i ^ S.radiusExponent})
    (hagT : ∀ i, ∃ h : ym.T i ∈ xm.η, xm.ρ ⟨_, h⟩ = XT.torusCoordinates (k + 1) i)
    (A : Subalgebra Λ H.K) (m : H.K) (hm : m ∈ xm.η) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ H.F.X) (hAη : A ≤ xm.η)
    (hπ : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, H.F.π R = spanIn R {m})
    (R : Subalgebra Λ (XT.KT (k + 1))) (hR : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap xm.η.val).map xm.ρ))) :
    pullback (XT.FX (k + 1)).X (XT.FX (k + 1)).π R = spanIn R {xm.ρ ⟨m, hm⟩} := by
  obtain ⟨W, hWm, hWo⟩ := xm.model
  have hRW : R ∈ W := hWo.1 ⟨A, hA, hAX, hAη, hR⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.pullback_level_succ_eq_span_pow_of_isBlowupModel hW hFN XT k hWm hRW]
  obtain ⟨hL, hAR⟩ := isLocalSubalgebra_and_map_le_of_mem_spec_normalization xm.ρ hR
  obtain ⟨RA, hRA, hRAη, hmap⟩ := exists_mem_spec_lying_under xm.ρ xm.ker hAη hL hAR
  obtain ⟨htη, htρ⟩ := hagT (Fin.last k)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueDescent.torusCoordinates_last] at htρ
  have h1 := hπ RA hRA
  rw [(hT RA (hAX hRA) (Fin.last k)).2] at h1
  have hm1 : m ∈ spanIn RA {ym.T (Fin.last k) ^ S.radiusExponent} := by
    rw [h1]; exact Submodule.subset_span rfl
  have ht1 : ym.T (Fin.last k) ^ S.radiusExponent ∈ spanIn RA {m} := by
    rw [← h1]; exact Submodule.subset_span rfl
  obtain ⟨a, ha, hae⟩ := exists_mul_of_mem_spanIn_singleton hm1
  obtain ⟨b, hb, hbe⟩ := exists_mul_of_mem_spanIn_singleton ht1
  have haη := hRAη ha
  have hbη := hRAη hb
  have e1 : xm.ρ ⟨m, hm⟩ = xm.ρ ⟨a, haη⟩ * XT.T k ^ S.radiusExponent := by
    rw [← htρ, ← map_pow, ← map_mul]; congr 1; exact Subtype.ext hae
  have e2 : XT.T k ^ S.radiusExponent = xm.ρ ⟨b, hbη⟩ * xm.ρ ⟨m, hm⟩ := by
    rw [← htρ, ← map_pow, ← map_mul]; congr 1; exact Subtype.ext hbe
  exact (spanIn_singleton_eq_of_mul_eq (hmap ⟨b, hbη⟩ hb).1 (hmap ⟨a, haη⟩ ha).1 e2 e1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination
