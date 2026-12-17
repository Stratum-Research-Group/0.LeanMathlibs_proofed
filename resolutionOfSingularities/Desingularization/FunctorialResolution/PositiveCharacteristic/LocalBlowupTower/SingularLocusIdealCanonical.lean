import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
import Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.GlobalCenterSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SingularLocusIdeal.Canonicity
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq (hGS : _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u}) : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularIdealCanonical.{u} := by
  intro k _ _ p _ _ s j R W Y hW hY b
  have := hW
  have := hY
  set A := Γ(W.variety.X, ⊤)
  set B := Γ(Y.variety.X, ⊤)
  set φ := b.morphism.appTop.hom
  have : Smooth b.morphism := b.smooth
  have hφ : φ.Smooth := HasRingHomProperty.appTop @Smooth b.morphism b.smooth
  let _ : Algebra A B := φ.toAlgebra
  have : Algebra.Smooth A B := RingHom.smooth_algebraMap.mp hφ
  have hopen : IsOpenMap (PrimeSpectrum.comap φ) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := A) (S := B)
  set T : Set (PrimeSpectrum A) := W.variety.X.toSpecΓ '' R.unresolvedLocus W with hTdef
  set I := PrimeSpectrum.vanishingIdeal T with hIdef
  have hIZ : PrimeSpectrum.zeroLocus (I : Set A) = closure T := by
    rw [hIdef, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
  have hIrad : I.IsRadical := by
    rw [hIdef]; exact PrimeSpectrum.isRadical_vanishingIdeal _
  have hW' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = I := _root_.Desingularization.FunctorialResolution.SingularLocusIdeal.span_vanishing_eq W.variety.X _
  have hnat : ∀ y : Y.variety.X, W.variety.X.toSpecΓ (b.morphism y) = PrimeSpectrum.comap φ (Y.variety.X.toSpecΓ y) := by
    intro y
    have h := congrArg (fun g : Y.variety.X ⟶ Spec (Γ(W.variety.X, ⊤)) => g y) (Scheme.toSpecΓ_naturality b.morphism)
    simp only [Scheme.Hom.comp_apply] at h
    exact h
  have hYimg : Y.variety.X.toSpecΓ '' R.unresolvedLocus Y = PrimeSpectrum.comap φ ⁻¹' T := by
    rw [_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.SmoothBaseChange.singularImage_eq_preimage R hGS b]
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨b.morphism y, hy, hnat y⟩
    · rintro ⟨w, hw, hq⟩
      obtain ⟨y, rfl⟩ := (Y.variety.X.isoSpec.hom.homeomorph).surjective q
      refine ⟨y, ?_, rfl⟩
      have h1 : W.variety.X.toSpecΓ (b.morphism y) = W.variety.X.toSpecΓ w := by rw [hnat y]; exact hq.symm
      have h2 : b.morphism y = w := (W.variety.X.isoSpec.hom.homeomorph).injective h1
      show b.morphism y ∈ R.unresolvedLocus W
      rw [h2]; exact hw
  have hY' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y = PrimeSpectrum.vanishingIdeal (PrimeSpectrum.comap φ ⁻¹' closure T) := by
    rw [hopen.preimage_closure_eq_closure_preimage (PrimeSpectrum.continuous_comap _),
      PrimeSpectrum.vanishingIdeal_closure, ← hYimg]
    exact _root_.Desingularization.FunctorialResolution.SingularLocusIdeal.span_vanishing_eq Y.variety.X _
  rw [hW', hY', ← hIZ, PrimeSpectrum.preimage_comap_zeroLocus, ← PrimeSpectrum.zeroLocus_span,
    ← Ideal.map_span, Ideal.span_eq, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact ((_root_.Desingularization.FunctorialResolution.SingularLocusIdeal.map_isRadical_of_smooth (A := A) (B := B) I hIrad).radical).symm

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
