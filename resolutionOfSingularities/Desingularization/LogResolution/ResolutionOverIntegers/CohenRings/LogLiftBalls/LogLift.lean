import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u w w'

structure LogLift (p : ℕ) {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']
    (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') where
  Φ : S →+* S'
  a : Fin n → Fin n' → ℕ
  a_zero : ∀ i l, l ∉ C'.xs → a i l = 0
  u : Fin n → S'
  u_unit : ∀ i, IsUnit (u i)
  hx : ∀ i ∈ C.xs, Φ (C.coord i) = (∏ l, C'.coord l ^ a i l) * u i
  v : S'
  v_unit : IsUnit v
  map_equation_eq_unit_mul : Φ (C.definingEquation p) = v * C'.definingEquation p
  wπ : S'
  wπ_unit : IsUnit wπ
  hπ : Φ (∏ i, C.coord i ^ C.α i) = (∏ l, C'.coord l ^ C'.α l) * wπ

def LogLiftFormalExpansionFunctorial {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    (n n' : ℕ) (S : Type w) (S' : Type w') [CommRing S] [CommRing S'] : Prop :=
  ∀ (C : StrictLogChart p n S) (C' : StrictLogChart p n' S') (L : LogLift p C C') (j' : S' →+* WittVector p O) (τ' : Fin n' → O)
    (J' : S' →+* MvPowerSeries (Fin n') (WittVector p O)) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)),
    IsLift V C' j' τ' → IsFormalExpansionMap C' j' J' → IsFormalExpansionMap C (j'.comp L.Φ) J →
    (∃ τ : Fin n → O, IsLift V C (j'.comp L.Φ) τ ∧
      V.v (∏ i, τ i ^ C.α i) = V.v (∏ l, τ' l ^ C'.α l)) ∧
    ∃ E : Fin n → MvPowerSeries (Fin n') (WittVector p O),
      (∀ i, MvPowerSeries.constantCoeff (E i) = 0) ∧
      (∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
        algebraMap (WittVector p O) _ (j' (L.Φ (C.logFactor i))) * E i) ∧
      ∀ s, MvPowerSeries.subst E (J s) = J' (L.Φ s)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
