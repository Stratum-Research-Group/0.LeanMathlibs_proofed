import Desingularization.FunctorialResolution.IntegralClosurePowers.BlowupChartCriterion.BlowupChartCriterionIsomorphism
import Desingularization.FunctorialResolution.IntegralClosurePowers.ChartCover
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

namespace BlowupChartCriterion

theorem iSup_opensRange_chart_eq_top (D : BlowupChartCriterion ρ s g d J O) :
    ⨆ a : {a // a ∈ s}, (Desingularization.Blowup.affineBlowupChart J (D.chartCenter a.2)).opensRange = ⊤ := by
  classical
  refine eq_top_iff.mpr ?_
  intro p _
  obtain ⟨c, hc⟩ := exists_mem_opensRange_blowupChart J p
  obtain ⟨q, rfl⟩ := hc
  haveI : q.asIdeal.IsPrime := PrimeSpectrum.isPrime _
  have hG : ((s.image g : Finset R) : Set R) = g '' (s : Set ι) := Finset.coe_image
  have hγ := Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J c
  obtain ⟨x, hx, u, hu, hxu⟩ := chart_cover_of_integralClosure_pow
    (Desingularization.Blowup.chartRingHom J c) q.asIdeal (s.image g) d D.exponent_pos J
    (by rw [hG]; exact D.span_pow_le) (by rw [hG]; exact D.integral_of_mem)
    (Desingularization.Blowup.chartRingHom J c (c : R)) hγ
    (fun y hy => ⟨Desingularization.Blowup.chartFraction J c ⟨y, hy⟩, by
      rw [Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J c ⟨y, hy⟩, mul_comm]⟩)
    (c : R) c.2 rfl
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hfr : Desingularization.Blowup.chartFraction J c (D.chartCenter hi) = u := by
    have h1 := Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J c (D.chartCenter hi)
    refine (mul_cancel_right_mem_nonZeroDivisors hγ).mp ?_
    rw [← h1, mul_comm u]
    exact hxu
  have hmem := mem_opensRange_blowupChart_of_chartFraction_not_mem J c (D.chartCenter hi) q (hfr ▸ hu)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hmem⟩

theorem isBlowup (D : BlowupChartCriterion ρ s g d J O) : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (Desingularization.Blowup.specIdealSheaf J) := by
  exact D.isBlowup_of_cover D.iSup_opensRange_chart_eq_top

end BlowupChartCriterion

end Desingularization.FunctorialResolution.IntegralClosurePowers
