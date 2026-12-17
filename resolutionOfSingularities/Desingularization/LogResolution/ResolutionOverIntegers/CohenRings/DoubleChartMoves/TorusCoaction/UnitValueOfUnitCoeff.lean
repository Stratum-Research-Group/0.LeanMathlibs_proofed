import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LaurentExponentShift
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormLaurent

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormTeichmullerMonomials  MvPolynomial

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.existsUnitValueOfUnitCoeff (Vp : PerfectCompleteValuation p O) : ExistsUnitValueOfUnitCoeff Vp := by
  classical
  intro σ _ G U ⟨d0, hd0⟩
  have hmax := valLtOneIdeal_isMaximal Vp
  let _ : Field (O ⧸ valLtOneIdeal Vp) := Ideal.Quotient.field _
  have := infinite_quotient_valLtOneIdeal Vp
  set f := Ideal.Quotient.mk (valLtOneIdeal Vp)
  set S : Finset σ := Finset.univ.filter (· ∈ U)
  have hGb : MvPolynomial.map f G ≠ 0 := by
    intro h
    have h1 := congrArg (MvPolynomial.coeff d0) h
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply, Ideal.Quotient.eq_zero_iff_mem, mem_valLtOneIdeal_iff,
      hd0] at h1
    exact lt_irrefl _ h1
  have hW : (∏ i ∈ S, (X i : MvPolynomial σ (O ⧸ valLtOneIdeal Vp))) * MvPolynomial.map f G ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i) hGb
  obtain ⟨x, hx⟩ : ∃ x : σ → O ⧸ valLtOneIdeal Vp,
      eval x ((∏ i ∈ S, (X i : MvPolynomial σ (O ⧸ valLtOneIdeal Vp))) * MvPolynomial.map f G) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hW (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  rw [eval_mul, map_prod] at hx
  simp only [eval_X] at hx
  have hprod := left_ne_zero_of_mul hx
  have hG := right_ne_zero_of_mul hx
  set lift := Function.surjInv (Ideal.Quotient.mk_surjective (I := valLtOneIdeal Vp))
  have hxl : ∀ i, f (lift (x i)) = x i := fun i => Function.surjInv_eq _ _
  refine ⟨fun i => lift (x i), fun i hi => ?_, ?_⟩
  · apply v_eq_one_of_not_mem_valLtOneIdeal
    intro hm
    apply hprod
    refine Finset.prod_eq_zero (i := i) (by simp [S, hi]) ?_
    rw [← hxl i]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hm
  · apply v_eq_one_of_not_mem_valLtOneIdeal
    intro hm
    apply hG
    have hx' : x = f ∘ (fun i => lift (x i)) := funext fun i => (hxl i).symm
    rw [hx', MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp, Ideal.Quotient.eq_zero_iff_mem]
    exact hm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
