import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PointOfEval
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FramePointsOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealNormPullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}
variable (S : PolydiscData V F₀ N X' P) (hRL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) (ξ : WittVector p O) (hξ : IsDistinguished V ξ)
  [IsDomain (UntiltRing V ξ)] (e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ)

theorem untiltFieldNorm_eval_boundaryMonomial (hξ' : IsDistinguished V ξ) (hCy : UntiltFieldIsValued V) {q : PolydiscPoint p O S.c.n l} (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e)
    (hlψ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ) :
    untiltFieldNorm V ξ (e ⟨toExtensionField S.c (boundaryMonomial S.c), toExtensionField_mem_laurentSubalgebra S.c X'.v _⟩) = V.v (∏ i, S.τ i ^ S.c.C.α i) := by
  obtain ⟨hnO, -, -, -, -, hOC, -⟩ := hCy ξ hξ'
  rw [he.1 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm, hOC, hnO]
  have h := UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent V S.c.C hξ' (q.2.1.toRingHom.comp S.J) S.τ
    (fun i hi => UntiltChartLift.untiltNorm_lift_coord V hlψ hξ' i hi)
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  exact h

variable (hadm : ∀ i, untiltFieldNorm V ξ (evalChartRing S hRL ξ e (algebraMap k S.chartRing (t i))) < 1)
  (hbdd : ∀ c : k, untiltFieldNorm V ξ (evalChartRing S hRL ξ e (algebraMap k S.chartRing c)) ≤ 1)

theorem isUnitIn_pointOfEval_support_homogeneousElement (hCy : UntiltFieldIsValued V) (hf1 : untiltFieldNorm V ξ (evalChartRing S hRL ξ e ⟨S.f, S.fT⟩) = 1) :
    IsUnitIn (pointOfEval S hRL ξ hξ e hadm hbdd).R S.f := by
  obtain ⟨-, -, -, -, hz, -, -⟩ := hCy ξ hξ
  refine isUnitIn_localizationAt (b := (⟨S.f, S.fT⟩ : S.chartRing)) fun h => ?_
  have h' := RingHom.mem_ker.1 h
  rw [h', (hz 0).2 rfl] at hf1
  exact zero_ne_one hf1

theorem pointOfEval_mem_untiltTube [IsLocalRing k] (hBase : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k) (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t)
    (hCy : UntiltFieldIsValued V) {q : PolydiscPoint p O S.c.n l} (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e)
    (hlψ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ)
    (hle : ∀ a : S.chartRing, untiltFieldNorm V ξ (evalChartRing S hRL ξ e a) ≤ 1) (hf1 : untiltFieldNorm V ξ (evalChartRing S hRL ξ e ⟨S.f, S.fT⟩) = 1) :
    pointOfEval S hRL ξ hξ e hadm hbdd ∈ untiltTube (V := V) (t := t) X'.F X'.F.X := by
  obtain ⟨-, -, -, -, hz, -, -⟩ := hCy ξ hξ
  have hRaQ : S.chartRing ≤ (pointOfEval S hRL ξ hξ e hadm hbdd).R := le_localizationAt _ _
  have hnπ := untiltFieldNorm_eval_boundaryMonomial S ξ e hξ hCy he hlψ
  have hτ0 : V.v (∏ i, S.τ i ^ S.c.C.α i) ≠ 0 := fun h => S.lift.2.1.2.1 (V.eq_zero _ h)
  have hπne : e ⟨toExtensionField S.c (boundaryMonomial S.c), toExtensionField_mem_laurentSubalgebra S.c X'.v _⟩ ≠ 0 := fun h => hτ0 (by rw [← hnπ, h, (hz 0).2 rfl])
  obtain ⟨m₀, hmp, -, hmem, hcen⟩ := exists_isPrime_ker_le_center_pointOfRingHom ξ hξ (evalChartRing S hRL ξ e) t hadm hbdd hCy hle
  have hfm : (⟨S.f, S.fT⟩ : S.chartRing) ∉ m₀ := by rw [hmem, hf1]; exact lt_irrefl _
  have hRc : localizationAt S.chartRing m₀ ∈ X'.F.X := S.spec_le _ ⟨m₀, hmp, rfl⟩ (isUnitIn_localizationAt hfm)
  have hfU := isUnitIn_pointOfEval_support_homogeneousElement S hRL ξ hξ e hadm hbdd hCy hf1
  have hlQ := isChartLift_pointOfEval S hRL ξ hξ e hadm hbdd hCy he hlψ
  obtain ⟨w', hw'⟩ := hT m t K' p O V hCy (pointOfEval S hRL ξ hξ e hadm hbdd)
  refine ⟨pointOfEval_support_mem_space S hRL ξ hξ e hadm hbdd hfU, one_mem_boundaryIdeal_pointOfEval_support S hRL ξ hξ e hadm hbdd hfU hπne, ⟨_, hRc, hcen⟩, ?_⟩
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hw', Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.idealNorm_congr (J' := pullToExtension F₀.X F₀.π) X'.piEq w',
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.idealNormPullToExtension k K K' F₀.X X'.F.X F₀.π w' (ToricExtensionTube.restrict w') F₀.var F₀.idl
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBase K K' F₀ l X') ⟨_, hRc, (GaussPoint.isCenter_iff_isCenteredAt hw').1 hcen⟩ (ToricExtensionTube.restrictsTo_restrict w'),
    OpenMoveReflexivity.idealNorm_boundaryIdeal_eq_seminorm_monomial hBase hPt S.c hlQ (by show comapBase w'.R = comapBase _; rw [hw'.1]) (fun g => hw'.2 _)]
  show (pointOfEval S hRL ξ hξ e hadm hbdd).seminorm (toExtensionField S.c (boundaryMonomial S.c)) < 1
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos (hRaQ (toExtensionField_mem_chartRing S _)), pointOfEval_eval_of_mem_laurentSubalgebra S hRL ξ hξ e hadm hbdd _ (toExtensionField_mem_laurentSubalgebra S.c X'.v _)]
  show ((untiltFieldNorm V ξ (e ⟨toExtensionField S.c (boundaryMonomial S.c), toExtensionField_mem_laurentSubalgebra S.c X'.v _⟩) : NNReal) : ℝ) < 1
  rw [hnπ]
  exact_mod_cast S.lift.2.1.2.2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
