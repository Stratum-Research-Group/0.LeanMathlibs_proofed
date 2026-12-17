import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TorsorTransportConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TorsorTransport

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

variable {E₁ E₂ : Type u} [CommRing E₁] [CommRing E₂] {nB : ℕ}

noncomputable def transport (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) : ZeroSectionNbhdMap E₂ nB where
  h := MvPolynomial.map ε.toRingHom τ₁.h
  h0 := by rw [MvPolynomial.constantCoeff_map, τ₁.h0, map_one]
  tau := (Localization.awayMap (MvPolynomial.map ε.toRingHom) τ₁.h).comp (τ₁.tau.comp ε.symm.toRingHom)

theorem localization_awayMap_algebraMap {R P : Type u} [CommRing R] [CommRing P] (f : R →+* P) (r x : R) :
    Localization.awayMap f r (algebraMap R (Localization.Away r) x) =
      algebraMap P (Localization.Away (f r)) (f x) :=
  IsLocalization.map_eq _ x

noncomputable abbrev transportAwayMap (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) :
    Localization.Away τ₁.h →+* Localization.Away (transport ε τ₁).h :=
  Localization.awayMap (MvPolynomial.map ε.toRingHom) τ₁.h

theorem transportMap_algebraMap (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) (x : MvPolynomial (Fin nB) E₁) :
    transportAwayMap ε τ₁ (algebraMap _ _ x) = algebraMap _ (Localization.Away (transport ε τ₁).h) (MvPolynomial.map ε.toRingHom x) :=
  localization_awayMap_algebraMap _ _ x

theorem transportMap_comp_algebraMap (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) :
    (transportAwayMap ε τ₁).comp (algebraMap (MvPolynomial (Fin nB) E₁) (Localization.Away τ₁.h)) =
      (algebraMap (MvPolynomial (Fin nB) E₂) (Localization.Away (transport ε τ₁).h)).comp
        (MvPolynomial.map ε.toRingHom) :=
  RingHom.ext fun x => transportMap_algebraMap ε τ₁ x

theorem transportMap_toLocalization (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) (e : E₁) :
    transportAwayMap ε τ₁ (τ₁.baseMap e) = (transport ε τ₁).baseMap (ε e) := by
  simp only [ZeroSectionNbhdMap.baseMap, RingHom.comp_apply, transportMap_algebraMap, MvPolynomial.map_C]
  rfl

theorem transportMap_var (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) (c : Fin nB) :
    transportAwayMap ε τ₁ (τ₁.fiberCoord c) = (transport ε τ₁).fiberCoord c := by
  simp only [ZeroSectionNbhdMap.fiberCoord, transportMap_algebraMap, MvPolynomial.map_X]

theorem transport_map_apply (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) (e : E₁) :
    (transport ε τ₁).tau (ε e) = transportAwayMap ε τ₁ (τ₁.tau e) := by
  show transportAwayMap ε τ₁ (τ₁.tau (ε.symm (ε e))) = _
  rw [RingEquiv.symm_apply_apply]

theorem transport_map_apply_symm (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) (e : E₂) :
    (transport ε τ₁).tau e = transportAwayMap ε τ₁ (τ₁.tau (ε.symm e)) := rfl

theorem isIdentityOnZeroSection_transport (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) (h : IsIdentityOnZeroSection τ₁) : IsIdentityOnZeroSection (transport ε τ₁) := by
  intro ev hOm hbv
  have h1 := h ((ε.symm.toRingHom.comp ev).comp (transportAwayMap ε τ₁))
    (by
      ext e
      change ε.symm (ev (transportAwayMap ε τ₁ (τ₁.baseMap e))) = e
      rw [transportMap_toLocalization]
      have := RingHom.congr_fun hOm (ε e)
      rw [RingHom.comp_apply, RingHom.id_apply] at this
      rw [this, RingEquiv.symm_apply_apply])
    (by
      intro c
      simp only [RingHom.comp_apply, transportMap_var, hbv c, map_zero])
  ext e
  have := congrArg (fun f => f (ε.symm e)) h1
  simp only [RingHom.comp_apply, RingHom.id_apply] at this
  simp only [RingHom.comp_apply, RingHom.id_apply, transport_map_apply_symm]
  apply ε.symm.injective
  simpa using this

theorem additive_transport (ε : E₁ ≃+* E₂) (τ₁ : ZeroSectionNbhdMap E₁ nB) (h : IsAdditiveInFiberCoords τ₁) : IsAdditiveInFiberCoords (transport ε τ₁) := by
  intro Dr _ e₁ e₂ e₃ h12 h13 hbv
  have key := h Dr (e₁.comp (transportAwayMap ε τ₁)) (e₂.comp (transportAwayMap ε τ₁)) (e₃.comp (transportAwayMap ε τ₁))
    (by
      ext e
      change e₂ (transportAwayMap ε τ₁ (τ₁.baseMap e)) = e₁ (transportAwayMap ε τ₁ (τ₁.baseMap e))
      rw [transportMap_toLocalization]
      exact RingHom.congr_fun h12 (ε e))
    (by
      ext e
      change e₃ (transportAwayMap ε τ₁ (τ₁.baseMap e)) = e₁ (transportAwayMap ε τ₁ (τ₁.tau e))
      rw [transportMap_toLocalization, ← transport_map_apply]
      exact RingHom.congr_fun h13 (ε e))
    (by
      intro c
      simp only [RingHom.comp_apply, transportMap_var]
      exact hbv c)
  ext e
  have := congrArg (fun f => f (ε.symm e)) key
  simp only [RingHom.comp_apply] at this
  simp only [RingHom.comp_apply, transport_map_apply_symm]
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TorsorTransport

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TorsorTransport

theorem exists_chart_transport : TransportAlongRingEquiv.{u} := by
  intro E₁ E₂ _ _ nB ε τ₁
  refine ⟨transport ε τ₁, rfl, ⟨transportAwayMap ε τ₁, transportMap_comp_algebraMap ε τ₁, fun e => transport_map_apply ε τ₁ e⟩, isIdentityOnZeroSection_transport ε τ₁, additive_transport ε τ₁, ?_⟩
  intro e he
  rw [transport_map_apply, he, transportMap_toLocalization]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility
