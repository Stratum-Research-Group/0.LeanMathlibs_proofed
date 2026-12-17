import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.AdjoinVariables
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.HomogeneousChartOfProdAffineSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {tt : Fin mt → k} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p tt} {l : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.baseChartAdjoinVariables_eq (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB = adjoinVariables cB.A X'.v := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables adjoinVariables
  congr 2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.isIntegrallyClosedIn_baseChartAdjoinVariables (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB) := by
  rw [baseChartAdjoinVariables_eq]
  exact integrallyClosedAdjoinIndependent k K K' cB.A X'.v X'.indep X'.gen cB.chart.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.exists_fraction_baseChartAdjoinVariables (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) :
    ∀ x : K', ∃ a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB, b ≠ 0 ∧ x = a / b := by
  rw [baseChartAdjoinVariables_eq]
  intro x
  have hup : ∀ a ∈ cB.A, algebraMap K K' a ∈ adjoinVariables cB.A X'.v := fun a ha => algebraMap_mem_adjoinVariables cB.A X'.v ha
  have hx : x ∈ IntermediateField.adjoin K (Set.range X'.v) := by rw [X'.gen]; trivial
  obtain ⟨r, hr, s, hs, hxrs⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases hs0 : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by rw [hxrs, hs0, div_zero, zero_div]⟩
  obtain ⟨d1, hd1, hd10, h1⟩ := HomogeneousAdjoin.exists_ne_zero_mul_mem_adjoin_of_mem_adjoin cB.A cB.chart.2.1 X'.v hr
  obtain ⟨d2, hd2, hd20, h2⟩ := HomogeneousAdjoin.exists_ne_zero_mul_mem_adjoin_of_mem_adjoin cB.A cB.chart.2.1 X'.v hs
  have hd1' : algebraMap K K' d1 ≠ 0 := (map_ne_zero _).2 hd10
  have hd2' : algebraMap K K' d2 ≠ 0 := (map_ne_zero _).2 hd20
  refine ⟨algebraMap K K' d2 * (algebraMap K K' d1 * r), Subalgebra.mul_mem _ (hup _ hd2) h1,
    algebraMap K K' d1 * (algebraMap K K' d2 * s), Subalgebra.mul_mem _ (hup _ hd1) h2,
    mul_ne_zero hd1' (mul_ne_zero hd2' hs0), ?_⟩
  rw [hxrs]; field_simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.algebraMap_mem_baseChartAdjoinVariables (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (s : cB.A) :
    algebraMap K K' (s : K) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB :=
  Algebra.subset_adjoin (Or.inl ⟨_, s.2, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.var_mem_baseChartAdjoinVariables (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X) (a : Fin l) : X'.v a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' cB :=
  Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.existsRingHomFromAdjoinVariables (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] {m : ℕ} (t : Fin m → Λ) : ExistsRingHomFromAdjoinVariables Λ p t := by
  intro K K' _ _ _ _ _ _ F₀ l X' cB Q _ ιB gv hFF
  let β : cB.A →+* Q := (Ideal.Quotient.lift (Ideal.span {cB.C.definingEquation p}) ιB fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, hFF, mul_zero]).comp cB.fch.ι
  let e := Subalgebra.equivOfEq _ _ (baseChartAdjoinVariables_eq X' cB)
  let ι1 := liftAdjoinVariables cB.A X'.indep β gv
  refine ⟨ι1.comp e.toRingHom, fun a y hy => ⟨algebraMap_mem_baseChartAdjoinVariables X' cB a, ?_⟩, fun a => ⟨var_mem_baseChartAdjoinVariables X' cB a, ?_⟩⟩
  · have h1 := liftAdjoinVariables_algebraMap cB.A X'.indep β gv a (algebraMap_mem_adjoinVariables cB.A X'.v a.2)
    have hβ : β a = ιB y := by simp only [β, RingHom.comp_apply, ← hy, Ideal.Quotient.lift_mk]
    rw [hβ] at h1
    exact h1
  · exact liftAdjoinVariables_var cB.A X'.indep β gv a (var_mem_adjoinVariables cB.A X'.v a)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
