import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToroidalZariskiCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricCoordinateSplitting
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

def ExistsToricDataOfCoordinateSplitting (p : ℕ) : Prop := ∀ (S : Type u) [CommRing S] [IsNoetherianRing S] (n r c : ℕ) (x : Fin n → S) (ex : Fin r → Fin n)
  (ey : Fin c → Fin n), Function.Bijective (Sum.elim ex ey) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisPair p x →
  ∃ T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ToricFPair p (nonnegOrthant r) c S,
    (∀ q : nonnegOrthant r, T.χ (Multiplicative.ofAdd q) = ∏ j, x (ex j) ^ (q.1 j).toNat) ∧ ∀ i, T.y i = x (ey i)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricCoordinateSplitting
