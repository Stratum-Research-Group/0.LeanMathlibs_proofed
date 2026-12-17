import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FiniteProductStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogBlowupEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GeometricInputs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LevelIdealRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FiniteIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantClosureOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LogRegularBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LevelIdealGluing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.EquivariantLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ConstantOnBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHullDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

namespace UntiltTubeInclusion
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {m : ℕ}

theorem untiltTube_subset_untiltTube {V : PerfectCompleteValuation p O} {t : Fin m → k} {j : ℕ} {F : EquivariantBoundaryVariety k K j} {A B : PointSpace k K} (h : A ⊆ B) :
    untiltTube (V := V) (t := t) F A ⊆ untiltTube (V := V) (t := t) F B := by
  rintro P ⟨h1, h2, ⟨R, hR, hc⟩, h4⟩
  exact ⟨h1, h2, ⟨R, h hR, hc⟩, h4⟩
end
end UntiltTubeInclusion

section
variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem logBlowupEquiv_of_comparisonLemma (h : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) : LogBlowupEquivariant k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt sb t φ hBW hAC hCy F₀ N l X' hBo _ W U m hW hU hInv hEq hmI hmInv
    hmM _
  exact (h K K' p O V κ red e mt sb t φ hBW hAC hCy F₀ (some N) l X' hBo W U hW hU hInv hEq).2 m hmI hmInv hmM
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance
