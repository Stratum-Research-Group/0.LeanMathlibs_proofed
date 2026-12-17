import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe w w'

structure LogChartHom (p : ℕ) {n n' : ℕ} {S : Type w} {S' : Type w'} [CommRing S] [CommRing S']
    (C : LogChart n S) (C' : LogChart n' S') where
  Φ : S →+* S'
  a : Fin n → Fin n' → ℕ
  a_zero : ∀ i l, l ∉ C'.xs → a i l = 0
  u : Fin n → S'
  u_unit : ∀ i, IsUnit (u i)
  hx : ∀ i ∈ C.xs, Φ (C.coord i) = (∏ l, C'.coord l ^ a i l) * u i
  v : S'
  v_unit : IsUnit v
  map_relation : Φ (C.equation p) = v * C'.equation p
  wπ : S'
  wπ_unit : IsUnit wπ
  hπ : Φ (∏ i, C.coord i ^ C.α i) = (∏ l, C'.coord l ^ C'.α l) * wπ

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
