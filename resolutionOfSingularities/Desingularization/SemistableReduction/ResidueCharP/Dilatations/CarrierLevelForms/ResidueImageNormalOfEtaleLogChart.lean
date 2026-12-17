import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFrameOfChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImageNormality
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem residueImageNormal_of_residueChartIsEtaleLogChart [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hE : ResidueChartIsEtaleLogChart g) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation)
    (hVL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) : Dilatation.ResidueImageNormalOfPhiEqTop g := by
  intro X h hρ R hR hRξ h1
  obtain ⟨A, L, 𝔰, G, Y, ξ, φ, K', ρ, F', c', a⟩ := X
  have hBk := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk
  have hBL' := hBL L.toDiscreteSubfieldOver
  obtain ⟨hRG, hcut⟩ := h.mem_good_and_cut_of_one_mem_boundary R hR hRξ h1
  obtain ⟨A', ⟨r, s, m, t, e, z, hlg⟩, hRA', hA'G⟩ := h.gok.lg R hRG
  have hA'R : A' ≤ R := (hBL'.spec_iff.1 hRA').2.1
  have hξA' : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' :=
    (hVL L.toDiscreteSubfieldOver).chart_mem h.ok.var (hA'G.trans h.gok.op.1) (h.gok.op.1 h.memG) (hA'R.trans hRξ)
  obtain ⟨r', eb, Q, W, a₀, hLC, hQ, -⟩ := hE A.K L A' r s m t e z hlg ξ hξA' h.str K' ρ hρ
  have hlocR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := (hBL'.spec_iff.1 hRA').1
  have hRimloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (imageSubalgebra ρ R) := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := exists_eq_residue_of_mem_residueImage hρ hRξ hz
    rcases hlocR _ hf with hu | hu
    · left
      refine ⟨hz, fun h0 => ?_, ?_⟩
      · have := (hρ.ker f).1 h0
        exact this.2 ⟨f.2, hu.2.1, hRξ hu.2.2⟩
      · have hfi : ρ ⟨(f : L.FormField)⁻¹, hRξ hu.2.2⟩ * ρ f = 1 := by
          rw [← map_mul]
          have : (⟨(f : L.FormField)⁻¹, hRξ hu.2.2⟩ : ξ) * f = 1 := Subtype.ext (inv_mul_cancel₀ hu.2.1)
          rw [this, map_one]
        rw [← eq_inv_of_mul_eq_one_left hfi]
        exact mem_imageSubalgebra _ hu.2.2
    · right
      have hx : ((1 - f : ξ) : L.FormField) = 1 - (f : L.FormField) := by push_cast; ring
      have hu' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R ((1 - f : ξ) : L.FormField) := by rw [hx]; exact hu
      have hz' : 1 - ρ f = ρ (1 - f) := by rw [RingHom.map_sub, map_one]
      rw [hz']
      refine ⟨mem_imageSubalgebra _ (by rw [hx]; exact hu.1), fun h0 => ((hρ.ker _).1 h0).2 ⟨(1 - f).2, hu'.2.1, hRξ hu'.2.2⟩, ?_⟩
      have hfi : ρ ⟨((1 - f : ξ) : L.FormField)⁻¹, hRξ hu'.2.2⟩ * ρ (1 - f) = 1 := by
        rw [← map_mul]
        have : (⟨((1 - f : ξ) : L.FormField)⁻¹, hRξ hu'.2.2⟩ : ξ) * (1 - f) = 1 := Subtype.ext (inv_mul_cancel₀ hu'.2.1)
        rw [this, map_one]
      rw [← eq_inv_of_mul_eq_one_left hfi]
      exact mem_imageSubalgebra _ hu'.2.2
  have hRimA' : imageSubalgebra ρ R ∈ Desingularization.LogRegularModels.spec (imageSubalgebra ρ A') := by
    refine hBk.spec_iff.2 ⟨hRimloc, imageSubalgebra_mono hA'R, fun z hz => ?_⟩
    obtain ⟨f, hf, rfl⟩ := exists_eq_residue_of_mem_residueImage hρ hRξ hz
    obtain ⟨a, ha, b, hbA, hbu, he⟩ := (hBL'.spec_iff.1 hRA').2.2 f hf
    have hb0 : ρ ⟨b, hRξ (hA'R hbA)⟩ ≠ 0 := fun h0 => ((hρ.ker _).1 h0).2 ⟨hRξ (hA'R hbA), hbu.2.1, hRξ hbu.2.2⟩
    refine ⟨ρ ⟨a, hRξ (hA'R ha)⟩, mem_imageSubalgebra _ ha, ρ ⟨b, hRξ (hA'R hbA)⟩, mem_imageSubalgebra _ hbA, ⟨mem_imageSubalgebra _ (hA'R hbA), hb0, ?_⟩, ?_⟩
    · have hfi : ρ ⟨b⁻¹, hRξ hbu.2.2⟩ * ρ ⟨b, hRξ (hA'R hbA)⟩ = 1 := by
        rw [← map_mul]
        have : (⟨b⁻¹, hRξ hbu.2.2⟩ : ξ) * ⟨b, hRξ (hA'R hbA)⟩ = 1 := Subtype.ext (inv_mul_cancel₀ hbu.2.1)
        rw [this, map_one]
      rw [← eq_inv_of_mul_eq_one_left hfi]
      exact mem_imageSubalgebra _ hbu.2.2
    · rw [eq_div_iff hb0, ← map_mul]
      congr 1
      apply Subtype.ext
      show (f : L.FormField) * b = a
      rw [he, div_mul_cancel₀ _ hbu.2.1]
  exact (hBk.pt ⟨_, hLC.1, hRimA'⟩).2.1

end Desingularization.SemistableReduction.LevelIdeals
