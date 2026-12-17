import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isLocalizedQuotientHom_localizedQuotient {S' : Type u} [CommRing S'] (a : S') (z : Ideal S') [z.IsPrime] (haz : a ∈ z)
    [(z.map (Ideal.Quotient.mk (Ideal.span {a}))).IsPrime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsLocalizedQuotientHom a z (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap a z) := by
  refine ⟨?_, fun b => ?_, fun m hm => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.isUnit_localizedQuotient a z haz m hm, fun y => ?_,
    fun y => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff a z haz y⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.localizedQuotient_eq_zero_iff a z haz]
    exact ⟨1, fun h => Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one z).2 h),
      by rw [one_mul]; exact Ideal.subset_span rfl⟩
  · obtain ⟨y, m, hm, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.exists_localizedQuotient_mul_eq a z haz b
    exact ⟨y, m, hm, h⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap
    rw [RingHom.comp_apply, IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime (z.map (Ideal.Quotient.mk (Ideal.span {a}))))
      (z.map (Ideal.Quotient.mk (Ideal.span {a})))]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltJacobianChartHasSeparableResidue.mk_mem_map_iff a z haz y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_fractionFieldHom {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι)
    (hCR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
    (ψ : S' →+* B) (hinj : ∀ s : D.S, ψ (L.Φ s) = 0 ↔ s ∈ Ideal.span {D.C.equation p}) :
    ∃ ιK : K →+* LL, ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s →
      ιK x = algebraMap B LL (ψ (L.Φ s)) := by
  haveI : IsFractionRing D.R K := (hB.chart hCR).2.1
  let g : D.S ⧸ Ideal.span {D.C.equation p} →+* B :=
    Ideal.Quotient.lift _ (ψ.comp L.Φ) (fun s hs => (hinj s).2 hs)
  have hg : ∀ s, g (Ideal.Quotient.mk _ s) = ψ (L.Φ s) := fun s => rfl
  let h₀ : D.R →+* LL := (algebraMap B LL).comp (g.comp D.ι)
  have hinj0 : Function.Injective h₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
    have h1 : ψ (L.Φ s) = 0 := by
      have : algebraMap B LL (g (D.ι x)) = 0 := hx
      rw [← hs, hg] at this
      exact (IsFractionRing.injective B LL) (by rw [this, map_zero])
    have h2 : D.ι x = 0 := by
      rw [← hs]
      exact Ideal.Quotient.eq_zero_iff_mem.2 ((hinj s).1 h1)
    exact hι.1 (by rw [h2, map_zero])
  refine ⟨IsFractionRing.lift hinj0, fun x s hxs => ?_⟩
  have := IsFractionRing.lift_algebraMap (K := K) hinj0 x
  rw [show (x : K) = algebraMap D.R K x from rfl, this]
  change algebraMap B LL (g (D.ι x)) = _
  rw [hxs, hg]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSection {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) : D.S →+* K :=
  (D.R.val : D.R →+* K).comp ((RingEquiv.ofBijective D.ι hι).symm.toRingHom.comp (Ideal.Quotient.mk _))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_chartSection_eq {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) (s : D.S) :
    ∃ x : D.R, D.ι x = Ideal.Quotient.mk _ s ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSection D hι s = (x : K) :=
  ⟨(RingEquiv.ofBijective D.ι hι).symm (Ideal.Quotient.mk _ s),
    (RingEquiv.ofBijective D.ι hι).apply_symm_apply _, rfl⟩

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartSection
