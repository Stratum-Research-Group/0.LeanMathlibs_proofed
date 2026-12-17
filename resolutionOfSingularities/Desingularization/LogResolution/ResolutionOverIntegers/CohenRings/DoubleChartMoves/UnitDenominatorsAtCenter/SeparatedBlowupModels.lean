import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter.IsSeparated {k K : Type u} [CommRing k] [Field K] [Algebra k K] (W : PointSpace k K) : Prop :=
  ∀ R ∈ W, ∀ R' ∈ W, ∀ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) →
    Dominates O R → Dominates O R' → R = R'

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter.isSeparated_normalizedBlowup (hb : ChartAxioms k) (hv : VarietyProperties k) (hi : IdealSheafProperties k) {W : PointSpace k K} {J : IdealSheaf k K} (hW : IsNormalVariety W)
    (hJ : IsCoherentIdeal W J) : IsSeparated (normalizedBlowup W J) := by
  intro R₁ h₁ R₂ h₂ O hO hd₁ hd₂
  obtain ⟨R, hR, -, -, -, -, -, -, hR₁⟩ := id h₁
  obtain ⟨R', hR', -, -, -, -, -, -, hR₂⟩ := id h₂
  have e : R = R' := hW.2 R hR R' hR' O hO (dominates_trans hR₁ hd₁) (dominates_trans hR₂ hd₂)
  subst e
  obtain ⟨-, -, T, -, -, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
  obtain ⟨s₁, hs₁, hs10, k₁⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₁, hR₁.1⟩
  obtain ⟨s₂, hs₂, hs20, k₂⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₂, hR₂.1⟩
  have k₁' := mem_spec_normalizedBlowupChart_of_dominates hb hs₁ hs₂ k₁ k₂ hd₁ hd₂ hs10 hs20
  have hOl : IsLocalSubalgebra O := (hb.val hO).1
  exact (hb.centre hOl ((NormalizedBlowupProperties.le_of_mem_spec k₂).trans hd₂.1)).unique ⟨k₁', hd₁⟩ ⟨k₂, hd₂⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter.chartAxioms_and_properties_of_isNoetherianRing [IsNoetherianRing k] : ChartAxioms k ∧ VarietyProperties k ∧ IdealSheafProperties k :=
  have hb := chartAxioms_of_isNoetherianRing k
  have hg := gradingProperties_of_chartAxioms (k := k) hb
  have hv := varietyProperties_of_gradingProperties k hb hg
  ⟨hb, hv, idealSheafProperties_of_varietyProperties (k := k) hb hg hv⟩
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter.eq_of_dominates_of_isSeparated {W : PointSpace k K} (hW : IsSeparated W) {S : Subalgebra k K} [IsLocalRing S] {R R' : Subalgebra k K}
    (hR : R ∈ W) (hR' : R' ∈ W) (d : Dominates S R) (d' : Dominates S R') : R = R' := by
  let L : LocalSubring K := ⟨S.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  have dO : Dominates O S := by
    refine ⟨fun x hx => hle hx, ?_⟩
    rintro x ⟨hxS, hxu⟩
    refine ⟨hle hxS, fun hu => hxu ?_⟩
    have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
      IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact ⟨hxS, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩
  exact hW R hR R' hR' O (fun x => B.mem_or_inv_mem x) ⟨d.1.trans dO.1, d.2.trans dO.2⟩
    ⟨d'.1.trans dO.1, d'.2.trans dO.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter.eq_of_isCenter_of_isSeparated (hC : UntiltFieldIsValued Vp) {W : PointSpace k K} (hW : IsSeparated W) (P : UntiltPoint Vp k K t)
    {R R' : Subalgebra k K} (hR : R ∈ W) (hR' : R' ∈ W) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (c' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') : R = R' := by
  have := isLocalRing_unitBall hC P
  exact eq_of_dominates_of_isSeparated hW hR hR' (dominates_unitBall_of_isCenter hC P c) (dominates_unitBall_of_isCenter hC P c')
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter.isSeparated_of_isOpenSubspace_isBlowupModel {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {V : PointSpace k K} (h : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) : IsSeparated V := by
  obtain ⟨hb, hv, hi⟩ := chartAxioms_and_properties_of_isNoetherianRing (k := k)
  obtain ⟨W, ⟨J, hJ, rfl⟩, hVW⟩ := h
  exact fun R hR R' hR' => isSeparated_normalizedBlowup hb hv hi F.var hJ.1 R (hVW.1 hR) R' (hVW.1 hR')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.SeparatedCenter
