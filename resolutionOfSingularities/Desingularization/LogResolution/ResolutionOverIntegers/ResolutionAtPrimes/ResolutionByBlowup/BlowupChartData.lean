import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionByBlowup.AffineChartImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts

structure BlowupChartData {S B : Scheme.{u}} (b : B ⟶ S) (K : S.IdealSheafData) (U : S.affineOpens) where
  Bc : Γ(S, U) → B.Opens
  le : ∀ a, Bc a ≤ b ⁻¹ᵁ (U : S.Opens)
  aff : ∀ a ∈ K.ideal U, IsAffineOpen (Bc a)
  cov : ∀ G : Set Γ(S, U), Ideal.span G = K.ideal U → ∀ x : B, x ∈ b ⁻¹ᵁ (U : S.Opens) →
    ∃ a ∈ G, x ∈ Bc a
  nzd : ∀ a ∈ K.ideal U, b.appLE U (Bc a) (le a) a ∈ nonZeroDivisors Γ(B, Bc a)
  dvd : ∀ a ∈ K.ideal U, ∀ k ∈ K.ideal U, ∃ t, b.appLE U (Bc a) (le a) a * t = b.appLE U (Bc a) (le a) k
  sub : ∀ a ∈ K.ideal U, ∀ y : Γ(B, Bc a), ∃ (n : ℕ) (r : Γ(S, U)), r ∈ K.ideal U ^ n ∧
    b.appLE U (Bc a) (le a) a ^ n * y = b.appLE U (Bc a) (le a) r
  bo : ∀ a ∈ K.ideal U, B.basicOpen (b.app U a) ≤ Bc a
  bo2 : ∀ a ∈ K.ideal U, ∀ a' ∈ K.ideal U, ∀ t : Γ(B, Bc a'),
    b.appLE U (Bc a') (le a') a' * t = b.appLE U (Bc a') (le a') a → B.basicOpen t ≤ Bc a

theorem nonempty_blowupChartData {S B : Scheme.{u}} {b : B ⟶ S} {K : S.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b K)
    (U : S.affineOpens) : Nonempty (BlowupChartData b K U) := by
  classical
  have hU : IsAffineOpen (U : S.Opens) := U.2
  obtain ⟨ιY, hoi, hrange, hcomm⟩ := exists_isOpenImmersion_affineBlowup hb hU
  let Bc : Γ(S, U) → B.Opens := fun a => if ha : a ∈ K.ideal U then
    ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤) else ⊥
  have hBc : ∀ a (ha : a ∈ K.ideal U),
      Bc a = ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤) := fun a ha => dif_pos ha
  have hle : ∀ a, Bc a ≤ b ⁻¹ᵁ (U : S.Opens) := fun a => by
    by_cases ha : a ∈ K.ideal U
    · rw [hBc a ha]; exact image_le_preimage_of_range_eq hrange _
    · simp only [Bc, dif_neg ha]; exact bot_le
  refine ⟨⟨Bc, hle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a ha
    rw [hBc a ha]
    exact isAffineOpen_image_chart _
  · intro G hG x hx
    obtain ⟨a, haG, ha, hxa⟩ := exists_mem_image_chart_of_span_eq hrange G hG x hx
    exact ⟨a, haG, by rw [hBc a ha]; exact hxa⟩
  · intro a ha
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)), b.appLE U W le' a ∈ nonZeroDivisors Γ(B, W) := by
      rintro W rfl le'
      exact appLE_mem_nonZeroDivisors_chart hU hcomm ⟨a, ha⟩ le'
    exact gen _ (hBc a ha) _
  · intro a ha k hk
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)), ∃ t, b.appLE U W le' a * t = b.appLE U W le' k := by
      rintro W rfl le'
      exact exists_mul_appLE_eq_appLE_of_mem hU hcomm ⟨a, ha⟩ le' k hk
    exact gen _ (hBc a ha) _
  · intro a ha
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)) (y : Γ(B, W)), ∃ (n : ℕ) (r : Γ(S, U)), r ∈ K.ideal U ^ n ∧
          b.appLE U W le' a ^ n * y = b.appLE U W le' r := by
      rintro W rfl le' y
      exact exists_pow_mul_eq_appLE_of_mem_pow hU hcomm ⟨a, ha⟩ le' y
    exact gen _ (hBc a ha) _
  · intro a ha
    show B.basicOpen (b.app U a) ≤ Bc a
    rw [hBc a ha]
    exact basicOpen_app_le_image_chart hU hcomm hrange a ha
  · intro a ha a' ha'
    show ∀ t : Γ(B, Bc a'), b.appLE U (Bc a') (hle a') a' * t = b.appLE U (Bc a') (hle a') a →
      B.basicOpen t ≤ Bc a
    rw [hBc a ha]
    have gen : ∀ (W : B.Opens) (_ : W = ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a', ha'⟩ ''ᵁ ⊤))
        (le' : W ≤ b ⁻¹ᵁ (U : S.Opens)) (t : Γ(B, W)), b.appLE U W le' a' * t = b.appLE U W le' a →
          B.basicOpen t ≤ ιY ''ᵁ (Desingularization.Blowup.affineBlowupChart (K.ideal ⟨U, hU⟩) ⟨a, ha⟩ ''ᵁ ⊤) := by
      rintro W rfl le' t ht
      exact basicOpen_le_image_chart_of_mul_eq hU hcomm ⟨a', ha'⟩ le' a ha t ht
    exact gen _ (hBc a' ha') _

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.NormalizedBlowup.BlowupTowers.BlowupCharts
