import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SpanInMonotonicity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealPullbackSucc
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealLevelPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DescentAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueAlgEquivDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealAtSuccessorLevel
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LevelFieldTranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CompatibleGenericPointMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationUnderComap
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

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination.pullback_boundaryIdeal_eq_span_zero [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum Λ] {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S)
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t 0) (ym : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H) (xm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H)
    (hag : ∀ x : S.e.η, ∃ hx : (x : S.KY) ∈ ym.η, ∃ hy : ym.ρ ⟨x, hx⟩ ∈ xm.η,
      xm.ρ ⟨_, hy⟩ = XT.toLevelField 0 (S.e.ρ x))
    (A : Subalgebra Λ H.K) (m : H.K) (hm : m ∈ xm.η) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ H.F.X)
    (hAη : A ≤ xm.η) (hπ : ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, H.F.π R = spanIn R {m})
    (R : Subalgebra Λ (XT.KT 0)) (hR : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap xm.η.val).map xm.ρ))) :
    pullback (XT.FX 0).X (XT.FX 0).π R = spanIn R {xm.ρ ⟨m, hm⟩} := by
  have hb := chartAxioms_of_isNoetherianRing Λ
  obtain ⟨hL, hAR⟩ := isLocalSubalgebra_and_map_le_of_mem_spec_normalization xm.ρ hR
  obtain ⟨RA, hRA, hRAη, hmap⟩ := exists_mem_spec_lying_under xm.ρ xm.ker hAη hL hAR
  have hRAX := hAX hRA
  obtain ⟨RYA, hRYA, hleA, hmapA, hdomA⟩ := exists_point_dominated_by_preimage ym xm hRAX hRAη hmap
  obtain ⟨hgen1, hgen2⟩ := map_boundaryIdeal_subset_and_generates ym xm hL hRAX hRAη hmap (hπ RA hRA) hRYA hleA hmapA hdomA
  have hRYAe : RYA ≤ S.e.η := by
    refine Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension.le_of_forall_mem_compositeValuationRing ym.ρ xm.ρ ym.ker xm.ker hb S.FY.var S.e.mem hRYA ?_ ?_
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := hag ⟨x, hx⟩
      refine ⟨h1, h2, fun hn => ?_⟩
      rw [h3, (S.e.ker ⟨x, hx⟩).2 hn, map_zero]
    · intro x hx
      exact ⟨hleA hx, hRAη (hmapA ⟨x, hleA hx⟩ hx)⟩
  have huniq : ∀ R1 ∈ S.F.X, Dominates (R.comap XT.base.toAlgHom) R1 →
      R1 = (RYA.comap S.e.η.val).map S.e.ρ := by
    intro R1 hR1 hd
    obtain ⟨RY1, hRY1, hle1, rfl⟩ := (S.e.pts R1).1 hR1
    have h1 := dominates_of_dominates_comap_base ym xm hag hRY1 hle1 hd
    have heq : RY1 = RYA :=
      VarietyProperties.eq_of_dominates_common hb S.FY.var hRY1 hRYA (isLocalSubalgebra_preimage ym.ρ ym.ker (isLocalSubalgebra_preimage xm.ρ xm.ker hL)) h1 hdomA
    subst heq; rfl
  have hπX := S.e.π_eq RYA hRYA hRYAe
  have hkey : ∀ x : S.e.η, (x : S.KY) ∈ S.FY.π RYA → XT.base (S.e.ρ x) ∈ spanIn R {xm.ρ ⟨m, hm⟩} := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hag x
    have e : XT.base (S.e.ρ x) = xm.ρ ⟨_, h2⟩ := h3.symm
    rw [e]
    have h4 := hgen1 ⟨_, h1⟩ hx
    obtain ⟨hzz, hz'⟩ := mem_and_map_mem_spanIn xm.ρ hRAη (fun x hx => (hmap x hx).1) (S := {m}) (T := {xm.ρ ⟨m, hm⟩})
      (by rintro s rfl; exact ⟨hm, Submodule.subset_span rfl⟩) _ h4
    exact hz'
  unfold pullback
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset
    rintro f ⟨R0, hR0, hd0, hf⟩
    rw [XT.π0 R0 hR0] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    refine map_mem_spanIn XT.base.toAlgHom (R0 := R0.comap XT.base.toAlgHom) (fun x hx => hd0.1 hx) ?_ g hg
    rintro f' ⟨R1, hR1, hd1, hf'⟩
    have hd' : Dominates (R.comap XT.base.toAlgHom) R1 := VarietyProperties.dominates_trans (dominates_comap XT.base hd0) hd1
    rw [huniq R1 hR1 hd', hπX] at hf'
    obtain ⟨x, hx, rfl⟩ := hf'
    exact hkey x hx
  · apply spanIn_subset_of_subset
    rintro _ rfl
    obtain ⟨W, ⟨J, -, rfl⟩, hWo⟩ := xm.model
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom0⟩ := hWo.1 ⟨A, hA, hAX, hAη, hR⟩
    obtain ⟨R1, hR1, -, -, -, -, -, -, hdom1⟩ := (XT.pts0 R0).1 hR0
    have hd' : Dominates (R.comap XT.base.toAlgHom) R1 := VarietyProperties.dominates_trans (dominates_comap XT.base hdom0) hdom1
    have hR1e := huniq R1 hR1 hd'
    have hS : ∀ s ∈ {z | ∃ x : ym.η, (x : S.KY) ∈ S.FY.π RYA ∧ z = ym.ρ x}, ∃ hs : s ∈ xm.η,
        xm.ρ ⟨s, hs⟩ ∈ spanIn R {f | ∃ R0 ∈ (XT.FX 0).X, Dominates R R0 ∧ f ∈ (XT.FX 0).π R0} := by
      rintro s ⟨x, hx, rfl⟩
      have hxR : (x : S.KY) ∈ RYA := ideal_subset_self S.FY.var S.FY.idl hRYA hx
      have hxe := hRYAe hxR
      obtain ⟨h1, h2, h3⟩ := hag ⟨x, hxe⟩
      refine ⟨hRAη (hmapA x hxR), Submodule.subset_span ⟨R0, hR0, hdom0, ?_⟩⟩
      rw [XT.π0 R0 hR0]
      refine ⟨S.e.ρ ⟨x, hxe⟩, Submodule.subset_span ⟨R1, hR1, hdom1, ?_⟩, ?_⟩
      · rw [hR1e, hπX]; exact ⟨⟨x, hxe⟩, hx, rfl⟩
      · exact h3.symm
    obtain ⟨hzz, hz'⟩ := mem_and_map_mem_spanIn xm.ρ hRAη (fun x hx => (hmap x hx).1) hS m hgen2
    exact hz'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PreimageDomination
