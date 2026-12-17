import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (N D : ℕ)
    (u : M →* Multiplicative ℕ) : ℚ :=
  (D : ℚ) * (ψ (B.cone (B.locate u).1) (B.locate u).2 + B.correction N u)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) (N D : ℕ)
    (u : M →* Multiplicative ℕ) : ℕ :=
  (⌊_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.scaledOrderFunction B ψ N D u⌋).toNat

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) : Set _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone := {c | ∃ s ∈ B.charts, B.cone s = c}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsPiecewiseLinearMinimum {M : Type u} [CommMonoid M] (φ : (M →* Multiplicative ℕ) → ℕ) : Prop :=
  ∃ L : Finset (M × M), L.Nonempty ∧ ∀ u : M →* Multiplicative ℕ,
    (∀ p ∈ L, (φ u : ℤ) ≤ ((Multiplicative.toAdd (u p.1) : ℕ) : ℤ) - ((Multiplicative.toAdd (u p.2) : ℕ) : ℤ)) ∧
    ∃ p ∈ L, (φ u : ℤ) = ((Multiplicative.toAdd (u p.1) : ℕ) : ℤ) - ((Multiplicative.toAdd (u p.2) : ℕ) : ℤ)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsFinitelyGeneratedPositiveLocus {M : Type u} [CommMonoid M] (φ : (M →* Multiplicative ℕ) → ℕ) : Prop :=
  ∃ s : Finset M, (↑s ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ) ∧ ∀ k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ, ∃ i ∈ s, ∃ p : M, k = i * p

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HasSaturatedFreeCharts {M : Type u} [CommMonoid M] (φ : (M →* Multiplicative ℕ) → ℕ) : Prop :=
  ∀ k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsSaturated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ) k) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFreeSharpening (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.chartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.centerSetOfOrder φ) k)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsAdmissibleOrderFunction (M : Type u) [CommMonoid M] (φ : (M →* Multiplicative ℕ) → ℕ) : Prop :=
  φ 1 = 0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsPiecewiseLinearMinimum φ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsFinitelyGeneratedPositiveLocus φ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HasSaturatedFreeCharts φ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum (M : Type u) [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid M ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsValidAtlasWithFullCones B ∧ B.IsProjective ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsLocalResolution (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.atlasCones B) ψ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples (P : ℕ → ℕ → Prop) : Prop :=
  ∃ N₀ D₀ : ℕ, 0 < D₀ ∧ ∀ N, N₀ ≤ N → ∀ j : ℕ, 0 < j → P N (j * D₀)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyPiecewiseLinearMinimum : Prop :=
  ∀ (M : Type u) [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M B ψ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples fun N D => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsPiecewiseLinearMinimum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N D)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallyFinitelyGeneratedPositiveLocus : Prop :=
  ∀ (M : Type u) [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M B ψ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples fun N D => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsFinitelyGeneratedPositiveLocus (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N D)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.EventuallySaturatedFreeCharts : Prop :=
  ∀ (M : Type u) [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone → (ℕ → ℚ) → ℚ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsGluingDatum M B ψ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HoldsEventuallyForMultiples fun N D => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.HasSaturatedFreeCharts (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.roundedOrderFunction B ψ N D)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.AdmissibleOrderFunctionIsoInvariant : Prop :=
  ∀ (M M' : Type u) [CommMonoid M] [CommMonoid M'] (e : M ≃* M') (φ : (M →* Multiplicative ℕ) → ℕ),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsAdmissibleOrderFunction M φ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.IsAdmissibleOrderFunction M' (fun u' => φ (u'.comp e.toMonoidHom))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.OrderFunctionGluing.Defs
