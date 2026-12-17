import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.natToIntHom : Multiplicative ℕ →* Multiplicative ℤ := (Nat.castAddMonoidHom ℤ).toMultiplicative

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom {M : Type u} [CommMonoid M] (u : M →* Multiplicative ℕ) :
    Algebra.GrothendieckGroup M →* Multiplicative ℤ :=
  Algebra.GrothendieckGroup.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.natToIntHom.comp u)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing {M : Type u} [CommMonoid M] (u : M →* Multiplicative ℕ) (g : Algebra.GrothendieckGroup M) : ℤ :=
  Multiplicative.toAdd (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairingHom u g)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis {M : Type u} [CommMonoid M] {n : ℕ} (e : Fin n → Algebra.GrothendieckGroup M)
    (r : Fin n → (M →* Multiplicative ℕ)) : Prop :=
  (∀ g : Algebra.GrothendieckGroup M, ∃ c : Fin n → ℤ, g = ∏ i, e i ^ c i) ∧
    ∀ i j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing (r j) (e i) = if i = j then 1 else 0

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularMinimumProperty : Prop :=
  ∀ (M : Type u) [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M B ψ →
    ∃ (N₀ d n : ℕ) (E : Finset ((Fin n → Algebra.GrothendieckGroup M) × (Fin n → (M →* Multiplicative ℕ)))),
      0 < d ∧ (∀ p ∈ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBasis p.1 p.2) ∧ ∀ N, N₀ ≤ N → ∃ V : Finset (Algebra.GrothendieckGroup M),
        (∀ u, ∀ w ∈ V, (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ)) ∧
        (∀ u, ∃ w ∈ V, (d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ)) ∧
        ∀ w ∈ V, ∃ p ∈ E, ∀ u, ((d : ℚ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N 1 u = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u w : ℚ) ↔ ∀ i, 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.pairing u (p.1 i))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnimodularCharts.UnimodularBases
