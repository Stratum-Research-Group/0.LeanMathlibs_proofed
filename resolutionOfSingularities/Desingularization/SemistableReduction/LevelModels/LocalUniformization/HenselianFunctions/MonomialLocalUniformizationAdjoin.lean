import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialFormChartRingAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRoots
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace MonomialLocalUniformization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [CompleteSpace Ω]
  [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem coe_image_univ_eq_range [DecidableEq Ω] {N : ℕ} (b : Fin N → Ω) : ((Finset.univ.image b : Finset Ω) : Set Ω) = Set.range b := by
  simp

theorem hasMonomialLocalUniformization_adjoinParams (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) {K : IntermediateField k Ω}
    (hE : HasMonomialLocalUniformization (normValuation Ω) K) (C : ValuationChart (normValuation Ω) K) {N : ℕ} {b : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) K.val b 1) :
    HasMonomialLocalUniformization (normValuation Ω) (adjoinParams K b) ∧ Algebra.EssFiniteType k (adjoinParams K b) := by
  classical
  obtain ⟨B, hB, hR⟩ := C.exists_isAffineModel_eq_centerSubalgebra
  have hb1 : ∀ z ∈ Finset.univ.image b, normValuation Ω z ≤ 1 := by
    intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact (hG.1 i).le
  have hA₀ := hB.sup_adjoin (Finset.univ.image b) hb1
  rw [coe_image_univ_eq_range] at hA₀
  set A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) with hA₀def
  refine ⟨(GroundFields.localUniformizationOneRingDirected hw (adjoinParams K b)).1 A₀ hA₀ (fun Ψ hΨ => ?_), hA₀.essFiniteType⟩
  obtain ⟨C', hCC', hC'⟩ := AdjoinedChartRings.exists_isRefinedBy_monomial_form_chartRingAdjoin (GroundFields.isAdmissibleBase hw) hG hE C Ψ hΨ
  obtain ⟨D, hD, hDxy, -⟩ := existsProductChart hw K C' N b hG
  have hC'D : C'.R ≤ D.R := by rw [hD]; exact le_sup_left.trans (le_centerSubalgebra _)
  have hbD : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) ≤ D.R := by
    rw [hD]; exact le_sup_right.trans (le_centerSubalgebra _)
  have hBC : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  have hmono : ∀ f, C'.IsMonomial f → D.IsMonomial f := by
    intro f ⟨γ, hγ, e, he, he1, a, hfe⟩
    rw [hDxy.isMonomial_iff]
    exact ⟨γ, hγ, e, hC'D he, he1, a, hfe⟩
  have hCR : ∀ g ∈ C.R, D.HasMonomialDenominator A₀ g := by
    intro g hg
    rw [hR] at hg
    obtain ⟨g₁, hg₁, h₁, hh₁, hh1, rfl⟩ := mem_centerSubalgebra.1 hg
    have hA : B ≤ A₀ := le_sup_left
    exact ValuationChart.HasMonomialDenominator.div (ValuationChart.HasMonomialDenominator.of_mem (hA hg₁)) (ValuationChart.HasMonomialDenominator.of_mem (hA hh₁))
      (D.isMonomial_of_valuation_eq_one (hC'D (hCC'.1.1 (hBC hh₁))) hh1)
  refine ⟨D, ValuationChart.hasMonomialDenominatorsOver_of_eq_centerSubalgebra hD (sup_le (hBC.trans (hCC'.1.1.trans hC'D)) hbD) ?_, fun ψ hψ => ?_⟩
  · let T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω :=
      { carrier := {g | D.HasMonomialDenominator A₀ g}
        mul_mem' := fun hf hg => ValuationChart.HasMonomialDenominator.mul hf hg
        add_mem' := fun hf hg => ValuationChart.HasMonomialDenominator.add hf hg
        algebraMap_mem' := fun c => ValuationChart.HasMonomialDenominator.of_mem (A₀.algebraMap_mem c) }
    have hT : C'.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range b) ≤ T := by
      refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
      · obtain ⟨b', hb', hm, hfb⟩ := hCC'.1.2 f hf
        exact ValuationChart.HasMonomialDenominator.trans hCR ⟨b', hb', hmono _ hm, hfb⟩
      · rintro _ ⟨i, rfl⟩
        exact ValuationChart.HasMonomialDenominator.of_mem ((le_sup_right : _ ≤ A₀) (Algebra.subset_adjoin ⟨i, rfl⟩))
    exact fun g hg => hT hg
  · obtain ⟨-, -, γ, hγ, u, hu, hu1, m, he⟩ := hC' ψ hψ
    rw [hDxy.isMonomial_iff]
    exact ⟨γ, hγ, u, hD ▸ hu, hu1, m, he⟩

end MonomialLocalUniformization
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
