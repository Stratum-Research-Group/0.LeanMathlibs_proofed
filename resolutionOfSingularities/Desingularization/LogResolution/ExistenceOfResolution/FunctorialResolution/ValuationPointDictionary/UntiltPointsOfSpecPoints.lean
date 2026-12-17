import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.FunctionFieldPoints
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.PointOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.UntiltPointsOfSpecPoints
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology

universe u

section
set_option linter.overlappingInstances false

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltFieldNorm_one (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {ξ : WittVector p O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 = 1 := by
  obtain ⟨-, hD, hmul, -, h0, -, -⟩ := hC ξ hd
  have := hD
  have h1 := hmul 1 1
  rw [one_mul] at h1
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 ≠ 0 := fun h => one_ne_zero ((h0 1).1 h)
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 * 1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ 1 := by rw [mul_one]; exact h1
  exact (mul_left_cancel₀ hne h2).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltNorm_le_one (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {ξ : WittVector p O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x ≤ 1 := by
  obtain ⟨-, -, -, -, -, h6, h7⟩ := hC ξ hd
  rw [← h6]; exact (h7 _).2 ⟨x, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltNorm_lt_one_iff (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {ξ : WittVector p O} (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x < 1 ↔ ¬ IsUnit x := by
  obtain ⟨-, hD, hmul, -, h0, h6, h7⟩ := hC ξ hd
  have := hD
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltFieldNorm_one Vp hC hd
  constructor
  · rintro hlt ⟨u, rfl⟩
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (u : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) *
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (algebraMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) ((u⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) = 1 := by
      rw [← hmul, ← map_mul, Units.mul_inv, map_one, h1]
    rw [h6, h6] at e
    have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltNorm_le_one Vp hC hd ((u⁻¹ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)ˣ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)
    have := (mul_le_of_le_one_right zero_le hle).trans_lt hlt
    rw [e] at this
    exact lt_irrefl _ this
  · intro hnu
    by_contra hge
    rw [not_lt] at hge
    apply hnu
    have hx0 : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x ≠ 0 := by
      intro h
      rw [← h6, h, (h0 0).2 rfl] at hge
      exact absurd hge (by norm_num)
    have hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) x)⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (algebraMap _ _ x) = 1 := by
      rw [← hmul, inv_mul_cancel₀ hx0, h1]
    have hxn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ x = 1 := le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltNorm_le_one Vp hC hd x) hge
    rw [h6, hxn, mul_one] at hz
    obtain ⟨y, hy⟩ := (h7 _).1 hz.le
    refine isUnit_iff_exists_inv.mpr ⟨y, ?_⟩
    apply IsFractionRing.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ)
    rw [map_mul, hy, map_one, mul_inv_cancel₀ hx0]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.perfectValuation_lt_one_iff (x : O) : Vp.v x < 1 ↔ ¬ IsUnit x := by
  constructor
  · rintro hlt ⟨u, rfl⟩
    have e : Vp.v (u : O) * Vp.v ((u⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have := (mul_le_of_le_one_right zero_le (Vp.le_one ((u⁻¹ : Oˣ) : O))).trans_lt hlt
    rw [e] at this
    exact lt_irrefl _ this
  · intro hnu
    by_contra hge
    rw [not_lt] at hge
    apply hnu
    have : x ∣ 1 := Vp.dvd_of_le 1 x (by rw [map_one]; exact hge)
    exact isUnit_of_dvd_one this

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S]
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

section
variable [Algebra k (WittVector p O)] (ξ : WittVector p O) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)]
  [IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)] (P' : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) ⟶ S) (hk : ∀ f g : k →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ, f = g)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K where
  ξ := ξ
  dist := hd
  R := M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')
  η := { _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) P' with
    commutes' := fun c => congrArg (fun f => f c)
      (hk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) P').comp (algebraMap k (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')))) (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ))) }
  ker := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eq_zero_iff M (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) P'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint_valuation (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (a : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint Vp M ξ hd P' hk).seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ ((Scheme.stalkClosedPointTo P').hom a) := by
  have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_generic_of_mem_closed M P' (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point M a)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.seminorm_eq_untiltFieldNorm_of_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint Vp M ξ hd P' hk) hm]
  have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint Vp M ξ hd P' hk).η ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a, hm⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) P' ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a, hm⟩ := rfl
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_closed]
  exact congrArg NNReal.toReal ((hC ξ hd).2.2.2.2.2.1 _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint_centre (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint Vp M ξ hd P' hk)).IsCentredAt (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) := by
  refine ⟨fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_generic_of_mem_closed M P' hf, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M).1 hf
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint Vp M ξ hd P' hk).seminorm _ ≤ 1 ∧ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint Vp M ξ hd P' hk).seminorm _ < 1 ↔ _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltPointOfSpecPoint_valuation Vp M ξ hd P' hk hC, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff, ← isUnit_map_iff (Scheme.stalkClosedPointTo P').hom a]
  refine ⟨by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltNorm_le_one Vp hC hd _, ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.untiltNorm_lt_one_iff Vp hC hd]
  exact NNReal.coe_lt_one

end

section
variable [IsDomain O] [IsLocalRing O] (P' : Spec (CommRingCat.of O) ⟶ S)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint Vp k K where
  R := M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P')
  η := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M (FractionRing O) P'
  ker := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_eq_zero_iff M (FractionRing O) P'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_valuation (a : S.presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp M P').seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a) = Vp.v ((Scheme.stalkClosedPointTo P').hom a) := by
  have hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a ∈ M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_generic_of_mem_closed M P' (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField_mem_point M a)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
  rw [dif_pos (show _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp M P').R from hm)]
  have e : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp M P').η ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a, hm⟩ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M (FractionRing O) P' ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P') a, hm⟩ := rfl
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField_closed, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_isLinear [Algebra k O] (hk : ∀ f g : k →+* FractionRing O, f = g) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp M P').IsLinearOverBase := by
  intro a h
  exact congrArg (fun f => f a) (hk ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.modelPointToField M (FractionRing O) P').comp (algebraMap k (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.genericPointImage P'))))
    ((algebraMap O (FractionRing O)).comp (algebraMap k O)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_centre [Algebra k O] (hk : ∀ f g : k →+* FractionRing O, f = g) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.TiltPointTwist.pointOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp M P') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_isLinear Vp M P' hk)).IsCentredAt (M.point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.closedPointImage P')) := by
  refine ⟨fun f hf => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.mem_generic_of_mem_closed M P' hf, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.mem_point_iff M).1 hf
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp M P').seminorm _ ≤ 1 ∧ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint Vp M P').seminorm _ < 1 ↔ _)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.tiltPointOfSpecPoint_valuation, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff, ← isUnit_map_iff (Scheme.stalkClosedPointTo P').hom a]
  refine ⟨by exact_mod_cast Vp.le_one _, ?_⟩
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.perfectValuation_lt_one_iff Vp]
  exact NNReal.coe_lt_one

end
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationPointDictionary.UntiltPointsOfSpecPoints
