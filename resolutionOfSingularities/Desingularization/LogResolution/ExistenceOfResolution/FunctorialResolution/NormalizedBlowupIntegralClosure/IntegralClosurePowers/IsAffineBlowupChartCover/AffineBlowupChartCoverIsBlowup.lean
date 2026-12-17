import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCoverOfIntegralOverIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartFractionBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverIsomorphisms
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverIsBlowup
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

section

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {d : ℕ} {J : Ideal R} {O : ι → X.Opens}

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.iSup_opensRange_chart_eq_top (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) :
    ⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.powGenerator a.2)).opensRange = ⊤ := by
  rw [eq_top_iff]
  intro p _
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_mem_opensRange_chart J p
  obtain ⟨q, rfl⟩ := hc
  have hJγ : ∀ x ∈ J, ∃ u, _root_.Desingularization.Blowup.chartRingHom J c x = _root_.Desingularization.Blowup.chartRingHom J c (c : R) * u := by
    intro x hx
    refine ⟨_root_.Desingularization.Blowup.chartFraction J c ⟨x, hx⟩, ?_⟩
    have := _root_.Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J c ⟨x, hx⟩
    rw [mul_comm]; exact this
  have : q.asIdeal.IsPrime := q.isPrime
  classical
  have hsp : Ideal.span ((s.image g : Finset R) : Set R) = Ideal.span (g '' (s : Set ι)) := by
    rw [Finset.coe_image]
  obtain ⟨a', ha', u, hu, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_cover_of_isIntegralOverIdeal (_root_.Desingularization.Blowup.chartRingHom J c) q.asIdeal (s.image g) d D.degree_pos J
    (by rw [hsp]; exact D.span_pow_le) (by rw [hsp]; exact D.isIntegralOverIdeal_of_mem)
    (_root_.Desingularization.Blowup.chartRingHom J c (c : R)) (_root_.Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J c) hJγ c c.2 rfl
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
  have hfrac : _root_.Desingularization.Blowup.chartFraction J c (D.powGenerator ha) = u := by
    have h1 := _root_.Desingularization.Blowup.chartRingHom_coe_eq_chartFraction_mul J c (D.powGenerator ha)
    have h2 : _root_.Desingularization.Blowup.chartRingHom J c (c : R) * (_root_.Desingularization.Blowup.chartFraction J c (D.powGenerator ha) - u) = 0 := by
      rw [mul_sub, mul_comm, ← h1, ← he]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.powGenerator]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp (_root_.Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J c)).1 _ h2)
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_chart_of_chartFraction_not_mem J c (D.powGenerator ha) q (by rw [hfrac]; exact hu)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hmem⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.isBlowupAlongIdealSheaf (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover ρ s g d J O) : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ (_root_.Desingularization.Blowup.specIdealSheaf J) :=
  D.isBlowupAlongIdealSheaf_of_iSup_eq_top D.iSup_opensRange_chart_eq_top

end

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsAffineBlowupChartCover.AffineBlowupChartCoverIsBlowup
