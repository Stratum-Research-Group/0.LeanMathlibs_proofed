import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.HomogeneousChartsOfSncLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncLocusHomogeneous
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem sncLocusIsHomogeneous_of_frobeniusLiftBase {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : k →+* κ} {e mt : ℕ} {sb : Fin e → k} {t : Fin mt → k} {ph : k →+* k} (hD : FrobeniusLiftBase k p κ red sb t ph)
    (hFN : FiniteNormalization k) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsBasicOpenIsSncAt k t) : SncLocusIsHomogeneous k t := by
  intro K _ _ _ j F hsc hpi W hW
  have hdom : ∀ R ∈ W, IsLocalSubalgebra R ∧ ∃ R0 ∈ F.X, Dominates R R0 := by
    obtain ⟨J, -, rfl⟩ := hW
    rintro R ⟨R0, hR0, -, -, -, A, -, hA, hd⟩
    exact ⟨((CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hD).spec_iff.1 hA).1, R0, hR0, hd⟩
  have hpr : ∀ R ∈ W, IsPrincipalAt (pullback F.X F.π) R := fun R hR => by
    obtain ⟨hl, R0, hR0, hd⟩ := hdom R hR
    obtain ⟨g, hg⟩ := hpi R0 hR0
    exact ⟨g, by rw [(CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties k hD).pull_at F.var hR0 hl hd, hg, ToricExtensionNormalizedBlowup.spanIn_spanIn_of_le hd.1]⟩
  have h1 := isCoveredByHomogeneousCharts_setOf_isSncAt hD hFN hGN hW (fun R hR i => by
    obtain ⟨-, R0, hR0, hd⟩ := hdom R hR
    exact Submodule.subset_span ⟨R0, hR0, hd, hsc R0 hR0 i⟩) hpr
  have e : {R | R ∈ W ∧ IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R} = {R ∈ W | IsSncAt (pullback F.X F.π) R} :=
    Set.ext fun R => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hpr R h.1⟩⟩
  rw [e]
  exact h1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLocus
