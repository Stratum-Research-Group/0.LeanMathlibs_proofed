import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCenterHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Submodule
universe u

namespace HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem isCenter_iff_isCenteredAt {P : UntiltPoint Vp k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) (R : Subalgebra k K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ↔ w.IsCentredAt R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter LocalSeminorm.IsCentredAt
  rw [h.1]
  simp only [h.2]

theorem untiltIdealNorm_eq_idealNorm {P : UntiltPoint Vp k K t} {w : LocalSeminorm k K} (h : P.LiesOver w) (W : PointSpace k K) (J : IdealSheaf k K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P = idealNorm W J w := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm idealNorm
  simp only [isCenter_iff_isCenteredAt h, h.2]

end HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties in
theorem blowupPointIsCenterOfUntiltPoint_of_normalizedBlowup (hN : NormalizedBlowupProperties Λ) : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ := by
  intro hB0 K _ _ _ O _ _ _ Vp j F eqv V T r₀ hP hW I hI _ _ R hR
  have hBig := hP.2.2.2.2.2.1
  have hB : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB0
  have hVar : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB0
  have hVT : ValuativeCriterion Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativeCriterion Λ hB0
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB0
  by_cases hn : (1 : K) ∈ pullback F.X F.π R
  · exact Or.inl hn
  right
  obtain ⟨⟨W, ⟨J0, -, rfl⟩, hVW⟩, -⟩ := hW
  have hR' := hR
  obtain ⟨R0, hR0, g, hg, hg0, A, hA, hRA, hdom⟩ := hR
  obtain ⟨normalChart, hA0, hR0A0, hsub⟩ := hVW.2 R0 hR0
  obtain ⟨S, Sfin, SA0, -, hSgen⟩ := hI normalChart hA0 hsub
  have hvar0 : IsNormalVariety (spec normalChart) := hVar.spec_var hA0
  have hA0R : normalChart ≤ R := ((hB.spec_iff.1 hR0A0).2.1).trans hdom.1
  have hRn : R ∈ normalizedBlowup (spec normalChart) I := ⟨R0, hR0A0, g, hg, hg0, A, hA, hRA, hdom⟩
  obtain ⟨s, -, -, hRs⟩ := (hN.charts (W := spec normalChart) hvar0 subset_rfl ⟨SA0, hSgen⟩).1 ⟨hRn, hA0R⟩
  have hPtR : IsChartPoint R := ⟨_, (hN.blc_chart hA0 Sfin).1, hRs⟩
  obtain ⟨w, wt, c⟩ := hVT.ex hPtR
  obtain ⟨R1, hR1, -, -, -, -, -, -, d1⟩ := hVW.1 hR0
  have dR : Dominates R R1 := ⟨d1.1.trans hdom.1, d1.2.trans hdom.2⟩
  have cR0 : w.IsCentredAt R0 := isCentredAt_of_dominates c hdom
  have c0 : w.IsCentredAt R1 := isCentredAt_of_dominates c dR
  have top1 : (1 : K) ∈ F.π w.R := by rw [wt]; exact one_mem_apply_top hVar F.var F.idl
  obtain ⟨T', tf, tsub, ⟨f, hfT, f0⟩, e⟩ := exists_finite_generators (isOpenSubspace_self F.var) F.idl hR1
  obtain ⟨⟨g', hgT, hg'⟩, hle⟩ := hPt.norm (J := F.π) F.var hR1 c0 tf ⟨f, hfT⟩ tsub e
  have pos : 0 < idealNorm F.X F.π w :=
    lt_of_lt_of_le (toFun_pos_of_point_eq_top wt f0) (hle f (by rw [e]; exact subset_span hfT))
  have lt1 : idealNorm F.X F.π w < 1 := by
    rw [hg']
    have gπ : g' ∈ F.π R1 := by rw [e]; exact subset_span hgT
    refine (c0.2 g' (tsub hgT)).2.2 fun u => hn ?_
    exact subset_span ⟨R1, hR1, dR, one_mem_of_isUnitIn (spanIn_eq_self (isOpenSubspace_self F.var) F.idl hR1) gπ u⟩
  have ln := Real.log_neg pos lt1
  obtain ⟨w', ⟨pw1, -⟩, pc, pn⟩ :=
    hPt.pow w (-1 / Real.log (idealNorm F.X F.π w)) (div_pos_of_neg_of_neg (by norm_num) ln)
  have pn' := pn F.X F.π F.var F.idl
  rw [Real.rpow_def_of_pos pos, mul_div_assoc', mul_neg_one, neg_div, div_self ln.ne] at pn'
  have wX : w'.R ∈ F.X := by rw [pw1, wt]; exact hVar.top F.var
  have w1 : (1 : K) ∈ F.π w'.R := by rw [pw1]; exact top1
  have elt : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hz : w' ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube F F.X := ⟨⟨wX, w1, R1, hR1, (pc R1).2 c0⟩, by rw [pn']; exact elt⟩
  obtain ⟨P, hPo⟩ := hBig w' hz
  have hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P = Real.exp (-1) := by rw [untiltIdealNorm_eq_idealNorm hPo]; exact pn'
  refine ⟨P, ⟨⟨hPo.1 ▸ wX, hPo.1 ▸ w1, ⟨R0, hR0, (isCenter_iff_isCenteredAt hPo R0).2 ((pc R0).2 cR0)⟩, by rw [hu]; exact elt⟩,
    by rw [hu]; exact elt⟩, hu, (isCenter_iff_isCenteredAt hPo R).2 ((pc R).2 c)⟩

theorem blowupPointIsCenterOfUntiltPoint_of_finiteNormalization (hFN : FiniteNormalization Λ) : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ := fun hB =>
  blowupPointIsCenterOfUntiltPoint_of_normalizedBlowup Λ p κ red s t φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN) hB

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
