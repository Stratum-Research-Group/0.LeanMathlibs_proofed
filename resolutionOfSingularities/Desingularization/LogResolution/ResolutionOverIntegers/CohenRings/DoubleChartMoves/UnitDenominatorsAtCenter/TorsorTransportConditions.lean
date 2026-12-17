import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

def ExistsTorsorAlgebraEquivOfChartEquiv (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (n₁ n₂ : ℕ) (S₁ S₂ : Type u) [CommRing S₁] [CommRing S₂] (C₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₁ S₁) (C₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n₂ S₂)
    (eS : S₁ ≃+* S₂) (hn : n₁ = n₂) (J₁ : Finset (Fin n₁)) (J₂ : Finset (Fin n₂)) (r' : ℕ),
    (∀ i, eS (C₁.coord i) = C₂.coord (Fin.cast hn i)) → (∀ i, C₂.α (Fin.cast hn i) = C₁.α i) →
    (∀ i, i ∈ J₁ ↔ Fin.cast hn i ∈ J₂) →
    ∃ ε : TorsorAlgebra p C₁ J₁ r' ≃+* TorsorAlgebra p C₂ J₂ r', (∀ s, ε (ofChartRing p C₁ J₁ r' s) = ofChartRing p C₂ J₂ r' (eS s)) ∧
      (∀ i (hi : i ∈ J₁) (hi' : Fin.cast hn i ∈ J₂),
        ε (torsorVar p C₁ J₁ r' (Sum.inl ⟨i, hi⟩)) = torsorVar p C₂ J₂ r' (Sum.inl ⟨Fin.cast hn i, hi'⟩)) ∧
      ∀ e, ε (torsorVar p C₁ J₁ r' (Sum.inr e)) = torsorVar p C₂ J₂ r' (Sum.inr e)

def TransportAlongRingEquiv : Prop :=
  ∀ (E₁ E₂ : Type u) [CommRing E₁] [CommRing E₂] (nB : ℕ) (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB),
    ∃ τ₂ : ZeroSectionNbhdMap E₂ nB, τ₂.h = MvPolynomial.map ε.toRingHom τ₁.h ∧
      (∃ prh : Localization.Away τ₁.h →+* Localization.Away τ₂.h,
        prh.comp (algebraMap (MvPolynomial (Fin nB) E₁) (Localization.Away τ₁.h)) =
          (algebraMap (MvPolynomial (Fin nB) E₂) (Localization.Away τ₂.h)).comp (MvPolynomial.map ε.toRingHom) ∧
        ∀ e, τ₂.tau (ε e) = prh (τ₁.tau e)) ∧
      (IsIdentityOnZeroSection τ₁ → IsIdentityOnZeroSection τ₂) ∧ (IsAdditiveInFiberCoords τ₁ → IsAdditiveInFiberCoords τ₂) ∧ ∀ e, τ₁.tau e = τ₁.baseMap e → τ₂.tau (ε e) = τ₂.baseMap (ε e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility
