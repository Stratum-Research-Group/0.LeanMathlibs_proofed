import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfSmallerChart
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.Lifts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorization
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.FractionRepresentation
section

open NNReal

universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.exists_fraction_representation (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {q : Ideal c₀.A} (hq : q.IsPrime) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) :
    ∃ sa sb : c₀.S, c₀.σ sb ∉ q ∧ (x : K) * ((c₀.σ sb : c₀.A) : K) = ((c₀.σ sa : c₀.A) : K) := by
  obtain ⟨a, b, hb, hx⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.mem_localizationAt_iff hq).1 x.2
  obtain ⟨sa, rfl⟩ := c₀.surj a
  obtain ⟨sb, rfl⟩ := c₀.surj b
  refine ⟨sa, sb, hb, ?_⟩
  rw [hx, div_mul_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.coe_ne_zero_of_not_mem hb)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.apply_mul_eq_of_representation (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (q : Ideal c₀.A) {B : Type u} [CommRing B] (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q →+* B)
    (g : c₀.S →+* B) (hφ : ∀ (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) (s : c₀.S), (x : K) = ((c₀.σ s : c₀.A) : K) → φ x = g s)
    {x : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q} {sa sb : c₀.S} (h : (x : K) * ((c₀.σ sb : c₀.A) : K) = ((c₀.σ sa : c₀.A) : K)) :
    φ x * g sb = g sa := by
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt c₀.A q
  have e1 : x * (⟨_, hle (c₀.σ sb).2⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c₀.A q) = ⟨_, hle (c₀.σ sa).2⟩ := Subtype.ext h
  rw [← hφ ⟨_, hle (c₀.σ sb).2⟩ sb rfl, ← map_mul, e1, hφ _ sa rfl]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.FractionRepresentation
