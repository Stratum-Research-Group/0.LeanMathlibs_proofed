import Desingularization.FunctorialResolution.LaurentCharts.ChartRatios.RatioSetsAndVertexMonomials
import Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSets
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSetFamilies
universe u

section

section

section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.idealFamily (𝔠 IS 𝔞d : Ideal A) (𝔡 : Fin r → Ideal A) : Bool ⊕ (Fin r × Bool) → Ideal A
  | .inl true => 𝔠
  | .inl false => IS
  | .inr (_, true) => 𝔞d
  | .inr (D, false) => 𝔡 D

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.generatorFamily (c s α : A) (δ : Fin r → A) : Bool ⊕ (Fin r × Bool) → A
  | .inl true => c
  | .inl false => s
  | .inr (_, true) => α
  | .inr (D, false) => δ D

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSet_subset_ratioSetFamily (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (c s α : A) (δ : Fin r → A) (hc : c ∈ 𝔠)
    (hc0 : algebraMap A (FractionRing A) c ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.idealFamily 𝔠 IS (𝔞 ^ d) 𝔡) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.generatorFamily c s α δ) := by
  rintro z ((((hz | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨D, y, hy, rfl⟩) | ⟨D, y, hy, rfl⟩)
  · refine ⟨.inl true, c, hc, ?_⟩
    rw [Set.mem_setOf_eq.mp hz]
    show (algebraMap A (FractionRing A) 1)⁻¹ = algebraMap A (FractionRing A) c / algebraMap A (FractionRing A) c
    rw [map_one, inv_one, div_self hc0]
  · exact ⟨.inl true, y, hy, rfl⟩
  · exact ⟨.inl false, y, hy, rfl⟩
  · exact ⟨.inr (D, true), y, hy, rfl⟩
  · exact ⟨.inr (D, false), y, hy, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily_subset (𝔠 𝔞 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (c s α : A) (δ : Fin r → A) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.ratioSetFamily (K := FractionRing A) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.idealFamily 𝔠 IS (𝔞 ^ d) 𝔡) (_root_.Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.generatorFamily c s α δ) ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.chartRatioSet 𝔠 𝔞 IS 𝔡 d 1 c s α δ := by
  rintro z ⟨(b | ⟨D, b⟩), y, hy, rfl⟩
  · cases b
    · exact Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)))
  · cases b
    · exact Or.inr ⟨D, y, hy, rfl⟩
    · exact Or.inl (Or.inr ⟨D, y, hy, rfl⟩)

end

end

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartSandwich.RatioSets.RatioSetFamilies
