import Desingularization.FunctorialResolution.SncCharts.Definitions
namespace Desingularization.FunctorialResolution.SncCharts.Ingredients.RegularFlatPullbackProperty
open IsLocalRing

universe u

section

def _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.SncDivisorPullsBackAlongRegularFlat : Prop :=
  ∀ (R R' : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R']
    [IsNoetherianRing R'] (φ : R →+* R') (t : R), φ.Flat → IsLocalHom φ →
    (∃ (e : ℕ) (w : Fin e → R'), Ideal.span ((φ '' (maximalIdeal R : Set R)) ∪ Set.range w) = maximalIdeal R' ∧
      ringKrullDim R' = ringKrullDim R + e) →
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {t}) Fin.elim0 → _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (Ideal.span {φ t}) Fin.elim0

end

end Desingularization.FunctorialResolution.SncCharts.Ingredients.RegularFlatPullbackProperty
