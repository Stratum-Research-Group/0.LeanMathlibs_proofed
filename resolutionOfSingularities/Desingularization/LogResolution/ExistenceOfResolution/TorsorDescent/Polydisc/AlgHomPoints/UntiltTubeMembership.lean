import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ChartLiftOfAlgHom
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealNormRestrictionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHomSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.UntiltTubeMembership
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
variable (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (hRL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
  [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)] (e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.untiltFieldNorm_eval_boundaryMonomial (hξ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l} (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom)
    (hlψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (e ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra S.c X'.v _⟩) = V.v (∏ i, S.τ i ^ S.c.C.α i) := by
  obtain ⟨hnO, -, -, -, -, hOC, -⟩ := hCy ξ hξ'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isEvalAt_apply_sectionToField S ξ e he, hOC, hnO]
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C hξ' (q.2.1.toRingHom.comp S.J) S.τ
    (fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hlψ hξ' i hi)
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isUnitIn_ofAlgHom_support_homogeneousElement (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
    (hf1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ ((e.comp (Subalgebra.inclusion hRL)) ⟨S.f, S.fT⟩) = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R S.f := by
  obtain ⟨-, -, -, -, hz, -, -⟩ := hCy ξ hξ
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt (b := (⟨S.f, S.fT⟩ : S.toricChartRing)) fun h => ?_
  have h' := RingHom.mem_ker.1 h
  rw [h', (hz 0).2 rfl] at hf1
  exact zero_ne_one hf1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_mem_untiltTube (hBase : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ExistsSeminormPointUnder k) (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
    {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l} (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom)
    (hlψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ)
    (hle : ∀ a : S.toricChartRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ ((e.comp (Subalgebra.inclusion hRL)) a) ≤ 1)
    (hf1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ ((e.comp (Subalgebra.inclusion hRL)) ⟨S.f, S.fT⟩) = 1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube (V := V) X'.F X'.F.X := by
  obtain ⟨-, -, -, -, hz, -, -⟩ := hCy ξ hξ
  have hRaQ : S.toricChartRing ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _
  have hnπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.untiltFieldNorm_eval_boundaryMonomial S ξ e hξ hCy he hlψ
  have hτ0 : V.v (∏ i, S.τ i ^ S.c.C.α i) ≠ 0 := fun h => S.lift.2.1.2.1 (V.eq_zero _ h)
  have hπne : e ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra S.c X'.v _⟩ ≠ 0 := fun h => hτ0 (by rw [← hnπ, h, (hz 0).2 rfl])
  obtain ⟨m, hmp, -, hmem, hcen⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.exists_prime_isCenterOf_ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL)) hCy hle
  have hfm : (⟨S.f, S.fT⟩ : S.toricChartRing) ∉ m := by rw [hmem, hf1]; exact lt_irrefl _
  have hRc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt S.toricChartRing m ∈ X'.F.X := S.spec_le _ ⟨m, hmp, rfl⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hfm)
  have hfU := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isUnitIn_ofAlgHom_support_homogeneousElement S hRL ξ hξ e hCy hf1
  have hlQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isChartLift_ofAlgHom S hRL ξ hξ e hCy he hlψ
  obtain ⟨w', hw'⟩ := hT K' p O V hCy (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL)))
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_support_mem_space S hRL ξ hξ e hfU, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.one_mem_boundaryIdeal_ofAlgHom_support S hRL ξ hξ e hfU hπne, ⟨_, hRc, hcen⟩, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_congr (J' := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullToExtension F₀.X F₀.π) X'.piEq w',
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k K K' F₀.X X'.F.X F₀.π w' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrict w') F₀.var F₀.idl
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase K K' F₀ l X') ⟨_, hRc, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hw').1 hcen⟩ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube.restrictsTo_restrict w'),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_boundaryIdeal_eq_seminorm_of_isLiftOf hBase hPt S.c hlQ (by show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase w'.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase _; rw [hw'.1]) (fun g => hw'.2 _)]
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) < 1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (hRaQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing S _)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_of_mem_laurentSubalgebra S hRL ξ hξ e _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra S.c X'.v _)]
  show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (e ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra S.c X'.v _⟩) : NNReal) : ℝ) < 1
  rw [hnπ]
  exact_mod_cast S.lift.2.1.2.2
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.UntiltTubeMembership
