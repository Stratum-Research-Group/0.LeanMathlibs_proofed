import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MapPointByAut
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem algHom_ext_of_eqOn_subalgebra (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (φ ψ : localizationAtCenterSubalgebra (normValuation Ω) B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (hB : ∀ f (hf : f ∈ B), φ ⟨f, le_centerSubalgebra B hf⟩ = ψ ⟨f, le_centerSubalgebra B hf⟩) : φ = ψ := by
  ext ⟨x, hx⟩
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  let G : localizationAtCenterSubalgebra (normValuation Ω) B := ⟨g, le_centerSubalgebra B hg⟩
  let H : localizationAtCenterSubalgebra (normValuation Ω) B := ⟨h, le_centerSubalgebra B hh⟩
  let Hi : localizationAtCenterSubalgebra (normValuation Ω) B := ⟨h⁻¹, ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩⟩
  have hX : (⟨g / h, ⟨g, hg, h, hh, h1, rfl⟩⟩ : localizationAtCenterSubalgebra (normValuation Ω) B) = G * Hi :=
    Subtype.ext (by simp [G, Hi, div_eq_mul_inv])
  have hH1 : H * Hi = 1 := Subtype.ext (by simp [H, Hi, mul_inv_cancel₀ h0])
  have hHi : φ Hi = ψ Hi := by
    have e1 : φ H * φ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have e2 : ψ H * ψ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have hne : φ H ≠ 0 := fun h0' => by rw [h0', zero_mul] at e1; exact zero_ne_one e1
    rw [← hB h hh] at e2
    exact mul_left_cancel₀ hne (e1.trans e2.symm)
  rw [hX, map_mul, map_mul, hB g hg, hHi]

variable {N : ℕ} (a : Fin N → Ω)

variable (k) in
abbrev localizedAdjoinRange : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))

theorem localizedAdjoinRange_le_of_adjoin_range_le {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ B) : localizedAdjoinRange k a ≤ localizationAtCenterSubalgebra (normValuation Ω) B := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem localizedAdjoinRange_le_productChartRing {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : localizedAdjoinRange k a ≤ productChartRing C a := localizedAdjoinRange_le_of_adjoin_range_le a le_sup_right

theorem apply_mem_localizedAdjoinRange (i : Fin N) : a i ∈ localizedAdjoinRange k a := le_centerSubalgebra _ (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem algHom_eq_of_mem_localizedAdjoinRange {B₁ B₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (h₁ : localizedAdjoinRange k a ≤ B₁) (h₂ : localizedAdjoinRange k a ≤ B₂) (φ : B₁ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (ψ : B₂ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (ha : ∀ i (f₁ : B₁) (f₂ : B₂), (f₁ : Ω) = a i → (f₂ : Ω) = a i → φ f₁ = ψ f₂) :
    ∀ (f₁ : B₁) (f₂ : B₂), (f₁ : Ω) = f₂ → (f₁ : Ω) ∈ localizedAdjoinRange k a → φ f₁ = ψ f₂ := by
  let φT := φ.comp (Subalgebra.inclusion h₁)
  let ψT := ψ.comp (Subalgebra.inclusion h₂)
  have hA : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ (AlgHom.equalizer (φT.comp (Subalgebra.inclusion (le_centerSubalgebra _)))
      (ψT.comp (Subalgebra.inclusion (le_centerSubalgebra _)))).map (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)).val := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, ha i _ _ rfl rfl, rfl⟩
  have hT : φT = ψT := algHom_ext_of_eqOn_subalgebra _ φT ψT fun f hf => by
    obtain ⟨z, hz, hzf⟩ := hA hf
    have : z = ⟨f, hf⟩ := Subtype.ext hzf
    rw [this] at hz
    exact hz
  intro f₁ f₂ e hf
  have := congrArg (fun F => F ⟨f₁, hf⟩) hT
  simp only [φT, ψT, AlgHom.comp_apply] at this
  have e1 : Subalgebra.inclusion h₁ ⟨(f₁ : Ω), hf⟩ = f₁ := Subtype.ext rfl
  have e2 : Subalgebra.inclusion h₂ ⟨(f₁ : Ω), hf⟩ = f₂ := Subtype.ext e
  rw [e1, e2] at this
  exact this

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
