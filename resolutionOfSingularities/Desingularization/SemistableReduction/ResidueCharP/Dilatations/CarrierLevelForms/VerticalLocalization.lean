import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueCharts
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.DominatedPointUniqueness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem mem_spec_of_le_of_isSeparatedVariety {K : Type u} [Field K] [Algebra g.Eb K] {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X)
    {R₁ A : Subalgebra g.vE.integer K} (hR₁ : R₁ ∈ X) (hAX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ X) (hAR : A ≤ R₁) : R₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A := by
  obtain ⟨⟨s, -, -, -, hXs⟩, hsep⟩ := hX
  have hR₁' : R₁ ∈ ⋃ B ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B := hXs ▸ hR₁
  simp only [Set.mem_iUnion] at hR₁'
  obtain ⟨B, -, hRB⟩ := hR₁'
  have hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R₁ := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hRB).1
  obtain ⟨R₀, ⟨hR₀A, hdom⟩, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.existsUnique_mem_spec_dominates hloc hAR
  have : IsLocalRing R₁ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_iff_isLocalRing.1 hloc
  obtain ⟨V, hV, hVR⟩ := exists_valuationSubring_dominates R₁
  have e := hsep R₁ hR₁ R₀ (hAX hR₀A) V hV hVR (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hVR hdom)
  rw [e]
  exact hR₀A

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem isVertical_of_uniformizerForm_mem_nonunits {R₁ : Subalgebra g.vE.integer K} (hpiS : L.uniformizerForm ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R₁)) : IsVertical g R₁ := by
  refine ⟨R₁.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), fun hu => hpiS.2 ?_⟩
  obtain ⟨y, hyE, hy1, hπy⟩ := L.unif g.π L.pim g.π_lt
  have hpi : L.incl L.uniformizerForm = algebraMap g.Eb K L.ϖ := L.compat L.subfieldUniformizer
  have hϖ0 : L.ϖ ≠ 0 := L.ne
  have hinv : L.incl (L.uniformizerForm⁻¹) ∈ R₁ := by
    rw [map_inv₀, hpi]
    have : (algebraMap g.Eb K L.ϖ)⁻¹ = algebraMap g.Eb K y * (algebraMap g.Eb K g.π)⁻¹ := by
      rw [← map_inv₀, ← map_inv₀, ← map_mul, hπy]
      congr 1
      have hy0 : y ≠ 0 := by
        rintro rfl
        exact g.π_ne (by rw [hπy, mul_zero])
      field_simp
    rw [this]
    exact R₁.mul_mem (R₁.algebraMap_mem (⟨y, hy1⟩ : g.vE.integer)) hu.2.2
  refine ⟨(L.restrictSubalgebra R₁).algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer), fun h0 => hϖ0 ?_, hinv⟩
  have : L.incl L.uniformizerForm = 0 := by rw [h0, map_zero]
  rw [hpi] at this
  exact (map_eq_zero_iff _ (algebraMap g.Eb K).injective).1 this
end

theorem isLocalizationOf_restrict_of_isInClosedFiber (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (hok : IsAdmissibleLevel A L) : ∀ m ∈ A.c.M, ∀ i, ∀ S ∈ L.formSpace A.variety, IsInClosedFiber L S →
    L.restrictSubalgebra (m.A i) ≤ S → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf (L.restrictSubalgebra (m.A i)) S := by
  intro m hm i S hS hv hle
  obtain ⟨R₁, hR₁, rfl⟩ := hS
  have hCL : IsChartDefinedOverForm L (m.A i) := (hok.pres m hm i).1
  have hAR : m.A i ≤ R₁ := by
    rw [hCL]
    exact Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact hle hx)
  have hsp := mem_spec_of_le_of_isSeparatedVariety A.F.var hR₁ (m.chart i).2.1 hAR
  obtain ⟨p, hp, rfl⟩ := hsp
  have hV := isVertical_of_uniformizerForm_mem_nonunits hv
  rw [(formOfVerticalLocalization kk g A.K L (m.A i) p hp hCL hV).2]
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalizationOf_localizationAt (Ideal.IsPrime.comap _)

theorem isLocalizationOfChartAtVertical (g : RankOneBase kk) : IsLocalizationOfChartAtVertical g := fun A L hok m hm i S hS hv hle => isLocalizationOf_restrict_of_isInClosedFiber A L hok m hm i S hS hv hle

end Desingularization.SemistableReduction.LevelIdeals
