import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.InteriorMonomialDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinMonomialsIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinMonomialsChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartMonoidExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricResolutionOfFlatSpreadAndToricLift
universe u
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace InteriorMonomialDenominator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange

theorem toricAdicChartExtendMonoid_of_chartMonomialProperties {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hM : ChartMonomialProperties Λ) : ToricAdicChartExtendMonoid Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ A r Q e α β hpu hA T Q' j hQ'T hQQ' hj hjc hcos
  have hQ : ∀ q ∈ Q, Fin.append q (0 : Fin 0 → ℤ) ∈ Q' := fun q hq => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero]
    exact hQQ' hq
  have hα' : Fin.append α (0 : Fin 0 → ℤ) ∈ Q' := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero]
    exact hQQ' T.αmem
  have hβ' : IsInterior Q' (Fin.append β (0 : Fin 0 → ℤ)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero]
    exact isInterior_mono T.toric hQQ' T.βint
  let tt : Fin 0 → Kˣ := fun i => i.elim0
  have hB1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ n : ℕ,
      a + n • Fin.append β (0 : Fin 0 → ℤ) = Fin.append b (0 : Fin 0 → ℤ) := by
    intro a _
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.exists_eq_sub_of_closure_eq_top T.toric.2.2 a
    obtain ⟨n, hn⟩ := T.βint.2 q₂ hq₂
    refine ⟨q₁ + (n • β - q₂), Q.add_mem hq₁ hn, n, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero]
    abel
  have hker := ker_toAdjoinMonomials_le_ker_tensorToChartQuotient T hQ hQ'T tt (toricFPairFlatOverMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}) adicCompletionNoetherian
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} p)
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u} hB1
  have T' := adjoinMonomialsChart T hQ hQ'T hα' tt (toricFPairFlatOverMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFlatModRegularElement.{u}) adicCompletionNoetherian
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtaleOfRelativelyPerfect.{u, u} p) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CompletionRelativelyPerfect.adicCompletionIsRelPerf.{u} p)
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.formallyEtale_of_formallyEtale_mod_nilpotent.{u, u, u} hker hB.noeth hA.1 hβ'
  have he : appendUnits e tt = e := by
    unfold appendUnits
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.units_map_algebraMap_self]
  rw [he, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.fin_append_zero, adjoinMonomials_self_field_eq] at T'
  have hN : ∀ x : K, IsIntegral (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) x → x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e :=
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.mem_of_isIntegral_of_exists_unitMonomial_mul_mem hM hB hpu T' toricFaceDuality
      (fun x hx => exists_unitMonomial_mul_mem_adjoinMonomials_of_isIntegral T.αmem hj T.emem hQQ' hjc hA.2.2 hcos hx)
  exact ⟨isNormalAffineChart_adjoinMonomials e hA hQ'T.1 hN, ⟨T'⟩⟩

end InteriorMonomialDenominator
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
