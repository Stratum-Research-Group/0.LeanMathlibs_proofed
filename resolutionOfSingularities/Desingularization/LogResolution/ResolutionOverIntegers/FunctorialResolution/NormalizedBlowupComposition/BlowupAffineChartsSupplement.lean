import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineBlowupSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.AffineChartImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCenterDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts {S B : Scheme.{u}} {b : B ⟶ S} {K : S.IdealSheafData} (hb : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b K)
    (U : S.affineOpens) : Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b K U) := by
  classical
  have hU : IsAffineOpen (U : S.Opens) := U.2
  obtain ⟨ιY, hoi, hrange, hcomm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_affineBlowup_openImmersion hb hU
  let Bc : Γ(S, U) → B.Opens := fun a => if ha : a ∈ K.ideal U then
    ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤) else ⊥
  have hBc : ∀ a (ha : a ∈ K.ideal U),
      Bc a = ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤) := fun a ha => dif_pos ha
  have hle : ∀ a, Bc a ≤ b ⁻¹ᵁ (U : S.Opens) := fun a => by
    by_cases ha : a ∈ K.ideal U
    · rw [hBc a ha]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.image_le_preimage_of_range_eq hrange _
    · simp only [Bc, dif_neg ha]; exact bot_le
  refine ⟨⟨Bc, hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha
    rw [hBc a ha]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isAffineOpen_blowupChart_image _
  · intro G hG x hx
    obtain ⟨a, haG, ha, hxa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_mem_blowupChart_image hrange G hG x hx
    exact ⟨a, haG, by rw [hBc a ha]; exact hxa⟩
  · intro a ha
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)), b.appLE U W le' a ∈ nonZeroDivisors Γ(B, W) := by
      rintro W rfl le'
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_center_mem_nonZeroDivisors hU hcomm ⟨a, ha⟩ le'
    exact gen _ (hBc a ha) _
  · intro a ha k hk
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)), ∃ t, b.appLE U W le' a * t = b.appLE U W le' k := by
      rintro W rfl le'
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_center_dvd hU hcomm ⟨a, ha⟩ le' k hk
    exact gen _ (hBc a ha) _
  · intro a ha
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)) (y : Γ(B, W)), ∃ (n : ℕ) (r : Γ(S, U)), r ∈ K.ideal U ^ n ∧
          b.appLE U W le' a ^ n * y = b.appLE U W le' r := by
      rintro W rfl le' y
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_exists_pow_mul_eq hU hcomm ⟨a, ha⟩ le' y
    exact gen _ (hBc a ha) _
  · intro a ha
    show B.basicOpen (b.app U a) ≤ Bc a
    rw [hBc a ha]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.basicOpen_app_le_chart hU hcomm hrange a ha
  · intro a ha a' ha'
    show ∀ t : Γ(B, Bc a'), b.appLE U (Bc a') (hle a') a' * t = b.appLE U (Bc a') (hle a') a →
      B.basicOpen t ≤ Bc a
    rw [hBc a ha]
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a', ha'⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)) (t : Γ(B, W)), b.appLE U W le' a' * t = b.appLE U W le' a →
          B.basicOpen t ≤ ιY ''ᵁ (_root_.Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤) := by
      rintro W rfl le' t ht
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.blowupChart_basicOpen_le_chart hU hcomm ⟨a', ha'⟩ le' a ha t ht
    exact gen _ (hBc a' ha') _

end

end
end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
