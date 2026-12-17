import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartAtSncPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StructureOfStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BoundaryZariskiCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.ToricChartNormalization
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BoundaryZariskiChartsSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.natCast_prime_ne_zero (hk : ∃ M : Submonoid ℤ, IsLocalization M k) {p : ℕ} (hp : p.Prime) : (p : K) ≠ 0 := by
  obtain ⟨M, hML⟩ := hk
  intro h
  have h1 : algebraMap k K (p : k) = 0 := by rw [map_natCast]; exact h
  rw [← map_zero (algebraMap k K)] at h1
  have h2 : algebraMap ℤ k (p : ℤ) = 0 := by
    rw [map_natCast]; exact FaithfulSMul.algebraMap_injective k K h1
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M k _).1 h2
  have hm0 : (m : ℤ) = 0 := by
    rcases mul_eq_zero.1 hm with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) hp.ne_zero
  have h0M : (0 : ℤ) ∈ M := hm0 ▸ m.2
  have := IsLocalization.uniqueOfZeroMem (M := M) (S := k) h0M
  have e : (1 : k) = 0 := Subsingleton.elim _ _
  have : (1 : K) = 0 := by rw [← map_one (algebraMap k K), e, map_zero]
  exact one_ne_zero this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.exists_boundaryZariskiChart_mem_spec (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0)
    (hsnc : ∀ R ∈ F₀.X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal F₀.π R) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ F₀.X) (h1 : (1 : K) ∉ F₀.π R₀) :
    ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F₀.p F₀.π F₀.X, R₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A := by
  obtain ⟨M, hML⟩ := hk
  have hpull := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq F₀ F₀.idl hR₀
  obtain ⟨c₀, hc₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsZariskiChartAtSncPoint k M hML K 0 F₀ F₀.X F₀.X R₀ (hM.self F₀).1
    ⟨subset_rfl, fun _ hR => hV.pt F₀.var hR⟩ hR₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.isStrictNormalCrossingsPrincipal_congr hpull.symm (hsnc R₀ hR₀))
    (by rw [hpull]; exact h1)
  let c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F₀.p F₀.π F₀.X :=
    { c₀ with pi := fun R hR => by rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossingsStructure.pullback_space_eq F₀ F₀.idl (c₀.sub hR)]; exact c₀.pi R hR }
  exact ⟨c, hc₀⟩

end
end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BoundaryZariskiChartsSupplement
