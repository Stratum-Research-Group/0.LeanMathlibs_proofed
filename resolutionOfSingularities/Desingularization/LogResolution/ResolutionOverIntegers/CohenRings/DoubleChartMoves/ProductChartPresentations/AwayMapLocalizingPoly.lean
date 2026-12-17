import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
namespace TiltChartGrading

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

section
variable {A B : Type*} [CommRing A] [CommRing B]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.awayMapOfEq (f : A →+* B) (r : A) (s : B) (hs : f r = s) :
    Localization.Away r →+* Localization.Away s := by
  subst hs; exact Localization.awayMap f r

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.awayMapOfEq_algebraMap (f : A →+* B) (r : A) (s : B) (hs : f r = s) (x : A) :
    awayMapOfEq f r s hs (algebraMap A _ x) = algebraMap B _ (f x) := by
  subst hs; simp [awayMapOfEq, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.away_ringHom_ext {r : A} {C : Type*} [CommRing C] (g₁ g₂ : Localization.Away r →+* C)
    (h : ∀ x, g₁ (algebraMap A _ x) = g₂ (algebraMap A _ x)) : g₁ = g₂ :=
  IsLocalization.ringHom_ext (Submonoid.powers r) (RingHom.ext h)
end

section
variable {E₀ E : Type u} [CommRing E₀] [CommRing E] {nB : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.map_map_symm_eq (ε : E₀ ≃+* E) (P : MvPolynomial (Fin nB) E) :
    MvPolynomial.map ε.toRingHom (MvPolynomial.map ε.symm.toRingHom P) = P := by
  rw [MvPolynomial.map_map]
  conv_rhs => rw [← MvPolynomial.map_id P]
  congr 1; exact RingHom.ext fun x => by simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.map_symm_map_eq (ε : E₀ ≃+* E) (P : MvPolynomial (Fin nB) E₀) :
    MvPolynomial.map ε.symm.toRingHom (MvPolynomial.map ε.toRingHom P) = P := by
  rw [MvPolynomial.map_map]
  conv_rhs => rw [← MvPolynomial.map_id P]
  congr 1; exact RingHom.ext fun x => by simp
end

section
variable {E₀ E : Type u} [CommRing E₀] [CommRing E] {nB : ℕ} (ε : E₀ ≃+* E) (τ : ZeroSectionNbhdMap E nB) (τ0 : ZeroSectionNbhdMap E₀ nB)
  (hh0 : τ0.h = MvPolynomial.map ε.symm.toRingHom τ.h) (prh0 : Localization.Away τ.h →+* Localization.Away τ0.h)
  (hprh0 : prh0.comp (algebraMap (MvPolynomial (Fin nB) E) (Localization.Away τ.h)) =
    (algebraMap (MvPolynomial (Fin nB) E₀) (Localization.Away τ0.h)).comp (MvPolynomial.map ε.symm.toRingHom))
  (ht0 : ∀ e, τ0.tau (ε.symm e) = prh0 (τ.tau e))
include hh0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.map_localizingPoly_eq : MvPolynomial.map ε.toRingHom τ0.h = τ.h := by rw [hh0, map_map_symm_eq]

include hprh0 ht0 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.map_mul_localizingPoly_pow_eq_map (y : E₀) (m : ℕ) (P : MvPolynomial (Fin nB) E₀)
    (hP : τ0.tau y * algebraMap _ _ τ0.h ^ m = algebraMap _ _ P) :
    τ.tau (ε y) * algebraMap _ _ τ.h ^ m = algebraMap _ _ (MvPolynomial.map ε.toRingHom P) := by
  set back := awayMapOfEq (MvPolynomial.map ε.toRingHom) τ0.h τ.h (map_localizingPoly_eq ε τ τ0 hh0)
  have hb : ∀ z, back (prh0 z) = z := by
    intro z
    have : back.comp prh0 = RingHom.id _ := away_ringHom_ext _ _ fun x => by
      have h1 := RingHom.congr_fun hprh0 x
      simp only [RingHom.comp_apply] at h1
      simp only [RingHom.comp_apply, h1, back, awayMapOfEq_algebraMap, map_map_symm_eq, RingHom.id_apply]
    exact RingHom.congr_fun this z
  have := congrArg back hP
  rw [map_mul, map_pow, awayMapOfEq_algebraMap, awayMapOfEq_algebraMap, map_localizingPoly_eq ε τ τ0 hh0] at this
  rw [← this]
  congr 1
  rw [← ε.symm_apply_apply y, ht0, hb, ε.apply_symm_apply]

include hprh0 ht0 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.TiltChartGrading.existsSignInvolution_map (h'0 : MvPolynomial (Fin nB) E₀) (hI : ExistsSignInvolution τ0 h'0) :
    ExistsSignInvolution τ (MvPolynomial.map ε.toRingHom h'0) := by
  obtain ⟨r0, i0, h1, h2, h3, h4⟩ := hI
  have hΦ : MvPolynomial.map ε.toRingHom (τ0.h * h'0) = τ.h * MvPolynomial.map ε.toRingHom h'0 := by
    rw [map_mul, map_localizingPoly_eq ε τ τ0 hh0]
  have hΨ : MvPolynomial.map ε.symm.toRingHom (τ.h * MvPolynomial.map ε.toRingHom h'0) = τ0.h * h'0 := by
    rw [map_mul, ← hh0, map_symm_map_eq]
  set Φ := awayMapOfEq _ _ _ hΦ
  set Ψ := awayMapOfEq _ _ _ hΨ
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z => RingHom.congr_fun
    (away_ringHom_ext (Ψ.comp Φ) (RingHom.id _) fun x => by
      simp only [RingHom.comp_apply, Φ, Ψ, awayMapOfEq_algebraMap, map_symm_map_eq, RingHom.id_apply]) z
  have hΦΨ : ∀ z, Φ (Ψ z) = z := fun z => RingHom.congr_fun
    (away_ringHom_ext (Φ.comp Ψ) (RingHom.id _) fun x => by
      simp only [RingHom.comp_apply, Φ, Ψ, awayMapOfEq_algebraMap, map_map_symm_eq, RingHom.id_apply]) z
  have hp : ∀ x, prh0 (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.map ε.symm.toRingHom x) := fun x =>
    RingHom.congr_fun hprh0 x
  have hr : ∀ x, r0 (algebraMap _ _ x) = algebraMap _ _ x := fun x => RingHom.congr_fun h1 x
  refine ⟨Φ.comp (r0.comp prh0), Φ.comp (i0.comp Ψ), ?_, ?_, ?_, ?_⟩
  · exact RingHom.ext fun x => by
      simp only [RingHom.comp_apply, hp, hr, Φ, awayMapOfEq_algebraMap, map_map_symm_eq]
  · intro e
    simp only [RingHom.comp_apply, Ψ, awayMapOfEq_algebraMap, MvPolynomial.map_C]
    rw [h2]; exact congrArg (fun z => Φ (r0 z)) (ht0 e)
  · intro c
    simp only [RingHom.comp_apply, Ψ, awayMapOfEq_algebraMap, MvPolynomial.map_X]
    rw [h3, map_neg]; simp only [Φ, awayMapOfEq_algebraMap, MvPolynomial.map_X]
  · exact RingHom.ext fun x => by
      simp only [RingHom.comp_apply, RingHom.id_apply, hΨΦ]
      rw [← RingHom.comp_apply i0 i0, h4, RingHom.id_apply, hΦΨ]
end

end TiltChartGrading
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
