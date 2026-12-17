import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialValueIntegrality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentMonomialValues
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.coordinate (c : ZariskiChart p F₀.π F₀.X) (i : Fin c.n) : K := ((c.xA i : c.A) : K)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.coordinateProduct (c : ZariskiChart p F₀.π F₀.X) : K := ∏ i ∈ c.C.xs, coordinate c i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.coordinate_mem_subalgebra (c : ZariskiChart p F₀.π F₀.X) (i : Fin c.n) : coordinate c i ∈ c.A := (Subtype.prop _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.invertedElement_mem_subalgebra (c : ZariskiChart p F₀.π F₀.X) : coordinateProduct c ∈ c.A := prod_mem fun i _ => coordinate_mem_subalgebra c i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.prod_coordinate_pow_exponent_eq (c : ZariskiChart p F₀.π F₀.X) :
    ((∏ i, c.xA i ^ c.C.α i : c.A) : K) = ∏ i, coordinate c i ^ c.C.α i := by
  simp [coordinate]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.prod_coordinate_pow_exponent_ne_zero (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) :
    ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ≠ 0 := by
  intro h0
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := F₀.idl c.A c.chart c.sub
  have htop : (⊤ : Subalgebra k K) ∈ spec c.A := hB.top c.chart.2.1
  have hf : f ∈ F₀.π ⊤ := by rw [hS ⊤ htop]; exact Submodule.subset_span hfS
  rw [c.pi ⊤ htop, h0] at hf
  change f ∈ Submodule.span _ {(0 : K)} at hf
  rw [Submodule.span_singleton_eq_bot.2 rfl] at hf
  exact hf0 hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.coordinate_ne_zero (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) {i : Fin c.n} (hi : i ∈ c.C.xs) : coordinate c i ≠ 0 := by
  intro h0
  apply prod_coordinate_pow_exponent_ne_zero hB c
  rw [prod_coordinate_pow_exponent_eq]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0]; exact zero_pow (by have := c.C.α_pos i hi; omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.invertedElement_ne_zero (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) : coordinateProduct c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi => coordinate_ne_zero hB c hi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.zpow_mem_of_mem_of_inv_mem {S : Subalgebra k K} {z : K} (h1 : z ∈ S) (h2 : z⁻¹ ∈ S) (a : ℤ) : z ^ a ∈ S := by
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem h1 n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact pow_mem h2 _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.coordinate_inv_mem_away (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    (coordinate c i)⁻¹ ∈ away c.A (coordinateProduct c) := by
  rw [hB.mem_away (invertedElement_mem_subalgebra c) (invertedElement_ne_zero hB c)]
  refine ⟨1, ?_⟩
  rw [pow_one, coordinateProduct, ← Finset.mul_prod_erase _ _ hi, mul_comm (coordinate c i), mul_assoc, mul_inv_cancel₀ (coordinate_ne_zero hB c hi),
    mul_one]
  exact prod_mem fun j _ => coordinate_mem_subalgebra c j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator.subalgebra_le_away (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (c : ZariskiChart p F₀.π F₀.X) : c.A ≤ away c.A (coordinateProduct c) := fun a ha => by
  rw [hB.mem_away (invertedElement_mem_subalgebra c) (invertedElement_ne_zero hB c)]; exact ⟨0, by rw [pow_zero, one_mul]; exact ha⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartBoundaryGenerator
