import Mathlib
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

structure ZeroSectionNbhdMap (E : Type u) [CommRing E] (nB : ℕ) where
  h : MvPolynomial (Fin nB) E
  h0 : MvPolynomial.constantCoeff h = 1
  tau : E →+* Localization.Away h

noncomputable abbrev ZeroSectionNbhdMap.baseMap {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) : E →+* Localization.Away τ.h :=
  (algebraMap (MvPolynomial (Fin nB) E) (Localization.Away τ.h)).comp MvPolynomial.C

noncomputable abbrev ZeroSectionNbhdMap.fiberCoord {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) (c : Fin nB) : Localization.Away τ.h :=
  algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) E)

def IsIdentityOnZeroSection {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) : Prop :=
  ∀ ev : Localization.Away τ.h →+* E, ev.comp τ.baseMap = RingHom.id _ → (∀ c, ev (τ.fiberCoord c) = 0) → ev.comp τ.tau = RingHom.id _

def IsAdditiveInFiberCoords {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) : Prop :=
  ∀ (Dr : Type u) [CommRing Dr] (e₁ e₂ e₃ : Localization.Away τ.h →+* Dr),
    e₂.comp τ.baseMap = e₁.comp τ.baseMap → e₃.comp τ.baseMap = e₁.comp τ.tau →
    (∀ c, e₂ (τ.fiberCoord c) = e₁ (τ.fiberCoord c) + e₃ (τ.fiberCoord c)) → e₃.comp τ.tau = e₂.comp τ.tau

def IsPointOfBasicOpen {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) {B : Type u} [CommRing B] (ρ : E →+* B)
    (β : Fin nB → B) (ρB : Localization.Away τ.h →+* B) : Prop :=
  ρB.comp τ.baseMap = ρ ∧ ∀ c, ρB (τ.fiberCoord c) = β c

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
