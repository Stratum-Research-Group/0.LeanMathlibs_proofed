import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoordinateRingPowerSeriesExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace SeriesTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem isFlowFamily_transportAlongEmbedding [CompleteSpace Ω] (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1)
    (hQc : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖(f' : Ω)‖ < 1 → ‖Q f'‖ < 1) (hlaw : ‖Q A.lawc‖ ≤ 1)
    {N : ℕ} {a : Fin N → Ω} {z' : L} {j : Fin N} {Φ : ParameterFamily L a} {Φ₁ : ParameterFamily Q.fieldRange a}
    {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hΦ : IsFlowFamily A z' j Φ) (hSgS : (A.Sg : Set Ω) ⊆ S) (hΦS : ∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S)
    (hz'S : (z' : Ω) ∈ S) (hz' : ‖(z' : Ω)‖ < 1) (haS : ∀ i, a i ∈ S)
    (htail : ∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S)
    (hπ1 : ∀ s : S, ‖π s‖ ≤ 1) (hπc : ∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1)
    (hπa : ∀ i (s : S), (s : Ω) = a i → π s = a i) (hπQ : ∀ (f : L) (s : S), (f : Ω) = s → π s = Q f)
    (hΦ₁ : ∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s)
    (hfix : ∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) :
    IsFlowFamily (transportAlongEmbedding Q A hQ hQc hlaw) (Q z') j Φ₁ := by
  set T := transportSeriesMap Q A.τ with hT
  set Y := Q z' * a j with hYdef
  have hY : ‖Y‖ < 1 := by
    set zS : S := ⟨z', hz'S⟩
    set aS : S := ⟨a j, haS j⟩
    have hπz : π zS = Q z' := hπQ z' zS rfl
    have hπaj : π aS = a j := hπa j aS rfl
    have hQz : ‖Q z'‖ < 1 := by rw [← hπz]; exact hπc zS hz'
    have haj : ‖a j‖ ≤ 1 := by rw [← hπaj]; exact hπ1 aS
    rw [hYdef, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) haj).trans_lt hQz
  have hQSn : ∀ x ∈ imageSubalgebra Q A, ‖x‖ ≤ 1 := by rintro _ ⟨s, hs, rfl⟩; exact hQ s hs
  have hbd : ∀ x : Q.fieldRange, (x : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A) → ∀ e, ‖seriesCoeff T e x‖ ≤ 1 := fun x hx e =>
    norm_le_one_of_mem_centerSubalgebra hQSn ((transportAlongEmbedding Q A hQ hQc hlaw).Sg_co x e hx)
  have hgen : ∀ s : L, s ∈ axisSubalgebra A → HasSum (fun e => seriesCoeff T e (equivFieldRange Q s) * Y ^ e) (Φ₁.g (Q s)) := by
    intro s hs
    have h := hasSum_coeff_toPowerSeries_of_mem_axisRing Q A hQ hΦ hSgS hz'S hz' haS htail hπ1 hπc hπa hπQ s hs ⟨Φ.g s, hΦS s hs⟩ rfl
    rw [hΦ₁ s ⟨Φ.g s, hΦS s hs⟩ hs rfl]
    simpa only [hT, seriesCoeff_transportSeriesMap] using h
  refine ⟨fun f' hf' => ?_, fun f hf => ?_⟩
  · obtain ⟨_, ⟨g0, hg0, rfl⟩, _, ⟨h0, hh0, rfl⟩, h1, hfe⟩ := hf'
    have hQh : ‖Q h0‖ = 1 := normValuation_eq_one_iff.1 h1
    set gE := equivFieldRange Q g0
    set hE := equivFieldRange Q h0
    have hE0 : hE ≠ 0 := by
      intro h'; have := congrArg Subtype.val h'; simp [hE] at this; rw [this, map_zero, norm_zero] at hQh; exact zero_ne_one hQh
    have hfx : f' = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hfe, div_eq_mul_inv])
    have hgm : ((gE : Q.fieldRange) : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A) := le_centerSubalgebra _ ⟨g0, hg0, rfl⟩
    have hhm : ((hE : Q.fieldRange) : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A) := le_centerSubalgebra _ ⟨h0, hh0, rfl⟩
    have him : ((hE⁻¹ : Q.fieldRange) : Ω) ∈ localizationAtCenterSubalgebra (normValuation Ω) (imageSubalgebra Q A) := by
      simpa [hE] using inv_mem_centerSubalgebra (X := imageSubalgebra Q A) ⟨h0, hh0, rfl⟩ h1
    have hsi := hasSum_seriesCoeff_inv T hY hE0 (hbd _ hhm) (hbd _ him) (hgen h0 hh0)
    have hsf := hasSum_seriesCoeff_mul T hY (hbd _ hgm) (hbd _ him) (hgen g0 hg0) hsi
    rw [hfx]
    change HasSum (fun e => seriesCoeff T e (gE * hE⁻¹) * Y ^ e) (Φ₁.g ((gE : Ω) * ((hE⁻¹ : Q.fieldRange) : Ω)))
    rw [map_mul]
    have : ((hE⁻¹ : Q.fieldRange) : Ω) = (Q h0)⁻¹ := by simp [hE]
    rw [this, map_inv₀]
    exact hsf
  · have hfz : f = equivFieldRange Q z' := Subtype.ext (by rw [hf]; rfl)
    obtain ⟨hτ, _⟩ := hΦ.2 z' rfl
    refine ⟨?_, ?_⟩
    · rw [hfz]
      change transportSeriesMap Q A.τ (equivFieldRange Q z') = _
      rw [transportSeriesMap_equivFieldRange, hτ, PowerSeries.map_C]; rfl
    · have := hfix f hf
      rw [hf] at this; exact this

end SeriesTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
