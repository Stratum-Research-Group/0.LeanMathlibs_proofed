import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PrincipalAwayCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem exists_isAffineChart_principal_of_mem_wallQuotientOpen (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) {A : LocalizedFrame vk} {N M : ℕ}
    {a b : IdealSheaf vk A.K} (hsI : IsCoherentIdealSheaf A.variety (wallQuotientIdeal A N M a b)) (hUo : IsOpenSubspace (wallQuotientOpen A N M a b) (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)))
    (ha : IsCoherentIdealSheaf A.variety a) (hb : IsCoherentIdealSheaf A.variety b) {R : Subalgebra vk.integer A.K} (hR : R ∈ wallQuotientOpen A N M a b) :
    ∃ (D : Subalgebra vk.integer A.K) (f g : A.K), GlobalPrincipalization.IsAffineChart D ∧ R ∈ spec D ∧ spec D ⊆ wallQuotientOpen A N M a b ∧ f ≠ 0 ∧
      g ≠ 0 ∧ (g / f)⁻¹ ∈ D ∧ ∀ R' ∈ spec D, pullback A.variety a R' = span R' {f} ∧ pullback A.variety b R' = span R' {g} := by
  set W := normalizedBlowup A.variety (wallQuotientIdeal A N M a b)
  have hWv : IsSeparatedVariety W := (hN.var A.F.var hsI).1
  have hWo : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  have hOver : IsOver W A.variety := fun R' hR' => by
    obtain ⟨Rx, hRx, _, _, _, _, _, _, hdom⟩ := hR'
    exact ⟨Rx, hRx, hdom⟩
  have hIa : IsCoherentIdealSheaf W (pullback A.variety a) := (hI.pull_idl A.F.var hWo hOver ha).1
  have hIb : IsCoherentIdealSheaf W (pullback A.variety b) := (hI.pull_idl A.F.var hWo hOver hb).1
  obtain ⟨D0, hD0, hRD0, hD0U⟩ := hUo.2 R hR
  obtain ⟨⟨f0, hf0, hfa⟩, ⟨g0, hg0, hgb⟩⟩ := exists_pullback_eq_span_singleton_of_mem_wallQuotientOpen hI hB hN hsI hR
  obtain ⟨φ, hφ, hφu, f, hf, hfD1⟩ := exists_away_principal_of_eq_span_singleton hB hIa hD0 (hD0U.trans hUo.1) hRD0 hfa hf0
  have hD1 := hB.away_chart hD0 hφ hφu.2.1
  have hD1s : spec (away D0 φ) ⊆ spec D0 := by
    rw [hD1.2]
    exact fun R' h => h.1
  have hRD1 : R ∈ spec (away D0 φ) := by
    rw [hD1.2]
    exact ⟨hRD0, hφu⟩
  obtain ⟨ψ, hψ, hψu, g, hg, hgD2⟩ :=
    exists_away_principal_of_eq_span_singleton hB hIb hD1.1 ((hD1s.trans hD0U).trans hUo.1) hRD1 hgb hg0
  have hD2 := hB.away_chart hD1.1 hψ hψu.2.1
  have hD2s : spec (away (away D0 φ) ψ) ⊆ spec (away D0 φ) := by
    rw [hD2.2]
    exact fun R' h => h.1
  have hRD2 : R ∈ spec (away (away D0 φ) ψ) := by
    rw [hD2.2]
    exact ⟨hRD1, hψu⟩
  have hU2 : spec (away (away D0 φ) ψ) ⊆ wallQuotientOpen A N M a b := (hD2s.trans hD1s).trans hD0U
  refine ⟨away (away D0 φ) ψ, f, g, hD2.1, hRD2, hU2, hf, hg, ?_,
    fun R' hR' => ⟨hfD1 R' (hD2s hR'), hgD2 R' hR'⟩⟩
  rw [hB.mem_local]
  intro R' hR'
  have hab := (hU2 hR').2.1
  rw [hfD1 R' (hD2s hR'), hgD2 R' hR'] at hab
  obtain ⟨r, hr, hrf⟩ := mem_span_singleton.1 (hab (subset_span _ _ rfl))
  have h : (g / f)⁻¹ = r := by
    rw [inv_div, hrf]
    field_simp
  rw [h]
  exact hr

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedCharts
