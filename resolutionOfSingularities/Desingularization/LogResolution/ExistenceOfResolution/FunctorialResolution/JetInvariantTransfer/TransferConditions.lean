import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundedInteriorJetInvariants
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.JetTransferAcrossCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type} (B : ι → Set V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B → ∀ (I : V.IdealSheafData) (T : Γ(V, ⊤)), π = Scheme.IdealSheafData.ofIdealTop (Ideal.span {T}) →
    ∀ (N : ℕ) (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O), χ₁.IsStrict π B → χ₂.IsStrict π B →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ₁ j₁ T → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMonomialOnChart χ₂ j₂ T →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ₁ j₁ I T N → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IdealNormBoundedByFunctionPow Vp χ₂ j₂ I T N →
    ∀ (Jg₁ : χ₁.S →+* MvPowerSeries (Fin χ₁.n) (WittVector p O)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ₁.C j₁ Jg₁ →
    ∃ (Jg₂ : χ₂.S →+* MvPowerSeries (Fin χ₂.n) (WittVector p O)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ₂.C j₂ Jg₂ ∧
    ∃ P : Matrix (Fin χ₂.n) (Fin χ₁.n) (WittVector p O),
    ∀ (Tl₁ : χ₁.S) (Tl₂ : χ₂.S), χ₁.IsLiftOfSection T Tl₁ → χ₂.IsLiftOfSection T Tl₂ →
      (∃ k ∈ χ₁.C.xs, ∃ (r : ℕ) (v : χ₁.S), IsUnit v ∧ Tl₁ = χ₁.C.coord k ^ r * v) →
      (∃ k ∈ χ₂.C.xs, ∃ (r : ℕ) (v : χ₂.S), IsUnit v ∧ Tl₂ = χ₂.C.coord k ^ r * v) →
    ∀ (g : χ₁.S) (rr σ : WittVector p O), Ideal.Quotient.mk _ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ₁.c) →
      j₁ g = j₁ Tl₁ ^ (N - 1) * rr + σ * j₁ (χ₁.C.equation p) →
      ∃ (K : ℕ) (h : Fin K → χ₂.S) (ρ τ b : Fin K → WittVector p O),
        (∀ k, Ideal.Quotient.mk _ (h k) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ₂.c) ∧
          j₂ (h k) = j₂ Tl₂ ^ (N - 1) * ρ k + τ k * j₂ (χ₂.C.equation p)) ∧
        j₁ g - ∑ k, b k * j₂ (h k) ∈ Ideal.span {j₁ (χ₁.C.equation p)} ∧
        ∀ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ g i - σ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (χ₁.C.equation p) i) -
          ∑ k, b k * ∑ l, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (h k) l - τ k * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l) * P l i ∈
            Ideal.span {j₁ Tl₁ ^ (N - 1), j₁ (χ₁.C.equation p)}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.RowReductionAcrossCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (π : V.IdealSheafData) {ι : Type} (B : ι → Set V),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p s π B → ∀ (I : V.IdealSheafData) (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (χ₁ χ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j₁ : χ₁.S →+* WittVector p O)
    (j₂ : χ₂.S →+* WittVector p O), χ₁.IsStrict π B → χ₂.IsStrict π B →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₂ j₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁ χ₂ j₁ j₂ →
    ∀ (Jg₁ : χ₁.S →+* MvPowerSeries (Fin χ₁.n) (WittVector p O)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ₁.C j₁ Jg₁ →
    ∃ (Jg₂ : χ₂.S →+* MvPowerSeries (Fin χ₂.n) (WittVector p O)), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ₂.C j₂ Jg₂ ∧
    ∃ (P : Matrix (Fin χ₂.n) (Fin χ₁.n) (WittVector p O)) (w : WittVector p O),
      j₁ (χ₁.C.equation p) = w * j₂ (χ₂.C.equation p) ∧
      (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ (χ₁.C.equation p) i - w * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l * P l i ∈ Ideal.span {j₁ (χ₁.C.equation p)}) ∧
      ∀ g : χ₁.S, Ideal.Quotient.mk _ g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ₁.c) →
      ∃ (K : ℕ) (h : Fin K → χ₂.S) (b : Fin K → WittVector p O) (β : Fin K → Fin χ₁.n → WittVector p O)
        (δ : WittVector p O),
        (∀ k, Ideal.Quotient.mk _ (h k) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I.comap χ₂.c)) ∧
        j₁ g - ∑ k, b k * j₂ (h k) = δ * j₂ (χ₂.C.equation p) ∧
        ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₁ g i - ∑ k, (b k * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (h k) l * P l i + j₂ (h k) * β k i) -
          δ * ∑ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff Jg₂ (χ₂.C.equation p) l * P l i ∈ Ideal.span {j₁ (χ₁.C.equation p)}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetInvariantTransfer.TransferConditions
