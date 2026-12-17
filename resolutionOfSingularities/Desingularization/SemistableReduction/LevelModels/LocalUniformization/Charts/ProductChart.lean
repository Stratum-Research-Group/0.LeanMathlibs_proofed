import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ToricChartAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselRootMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartRankSucc
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ProductChartDecomposition
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ProductCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialDenominators

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_isProductChart_adjoin_of_pow_ne [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (hPowNotInK : ∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' :=
  exists_isProductChart_adjoin_of_rank_succ hw hA hR hP hS hT K C a hG hPowNotInK

theorem exists_isProductChart_adjoin_of_pow_eq [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a)
    (hold : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' :=
  ProductChartsFromDecompositions.exists_isProductChart_of_pow_value_mem hw hA hR hP hS hT K C a hG hold

theorem exists_isProductChart_adjoin [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (K : IntermediateField k Ω) (C : ValuationChart w K) (a : Ω) (hG : IsGaussVariable w K a) :
    ∃ C' : ValuationChart w (K ⊔ k⟮a⟯), IsProductChart C a C' := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ ∃ h ∈ K, w a ^ n = w h
  · exact exists_isProductChart_adjoin_of_pow_eq hw hA hR hP hS hT K C a hG h
  · exact exists_isProductChart_adjoin_of_pow_ne hw hA hR hP hS hT K C a hG fun n hn h' hh e => h ⟨n, hn, h', hh, e⟩

theorem existsProductChart_of_existsToricRefinement [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w) (hR : RatRankResTrdegOfGaussExtension k Ω w) (hP : PerronMultiplicative k Ω w) (hS : ChartExtendsSameResidue k Ω w)
    (hT : ChartExtendsTranscendentalResidue k Ω w) (hTor : ExistsToricRefinement k Ω w) : ExistsProductChart k Ω w := by
  classical
  intro K C a hG S
  obtain ⟨C', hC'⟩ := exists_isProductChart_adjoin hw hA hR hP hS hT K C a hG
  set u : Option (Fin C.r) → Ω := fun o => Option.elim o a C.x with hu
  have hum : ∀ o, C'.IsMonomial (u o) := by
    rintro (_ | i)
    · exact hC'.2.1
    · exact hC'.2.2.1 i
  have hmono : ∀ ψ ∈ S.image (laurentMonomial u), C'.IsMonomial ψ := by
    intro ψ hψ
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hψ
    exact ValuationChart.IsMonomial.prod _ fun o _ => (hum o).zpow (n o)
  obtain ⟨C'', hLE, hsees, -, ⟨e, γ, γ₀, hγ, -⟩, -, -, hxy, hW, -⟩ :=
    hTor _ C' (S.image (laurentMonomial u)) hmono (1 / 2) (by norm_num)
  exact ⟨C'', isProductChart_of_isRefinedBy_boundaryCoord hC' hLE e γ hγ hxy hW,
    fun n hn => hsees _ (Finset.mem_image.2 ⟨n, hn, rfl⟩)⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
