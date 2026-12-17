import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.ModelOfNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.UntiltChartSurjection
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.intCast_epi_of_isLocalization (Λ : Type u) [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasUniqueRingHoms Λ := by
  intro B _ f g
  exact IsLocalization.ringHom_ext M (RingHom.ext_int _ _)

section
variable {p : ℕ} [Fact p.Prime] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) : D.S →+* D.R :=
  (RingEquiv.ofBijective D.ι hι).symm.toRingHom.comp (Ideal.Quotient.mk _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_eq_of_mk (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) (s : D.S) (x : D.R)
    (h : D.ι x = Ideal.Quotient.mk _ s) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι s = x := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [← h]
  exact (RingEquiv.ofBijective D.ι hι).symm_apply_apply x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_surjective (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι) :=
  (RingEquiv.ofBijective D.ι hι).symm.surjective.comp Ideal.Quotient.mk_surjective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_ker (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) :
    RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι) = Ideal.span {D.C.equation p} := by
  ext s
  simp only [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    map_eq_zero_iff _ (RingEquiv.injective _), Ideal.Quotient.eq_zero_iff_mem]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_boundaryMonomial (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι (∏ i, D.C.coord i ^ D.C.α i) = D.πR :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_eq_of_mk D hι _ _ D.hπ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltZariskiChart (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (hι : Function.Bijective D.ι) (hch : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R)
    (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K) (hsub : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R ⊆ U) (hpi : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart.mk D.n D.S D.C D.R hch hsub (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection D hι) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_surjective D hι) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_ker D hι)
    (fun R hR => by rw [hpi R hR, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.untiltChartSurjection_boundaryMonomial])

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.UntiltChartSurjection
