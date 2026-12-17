import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ResidueExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RegularParametersAscend
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartAsLocalization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace IdealNormComparison

section
variable {kb Kb : Type u} [Field kb] [Field Kb] [Algebra kb Kb]

theorem idealNorm_nonneg_and_le_of_mem_pullback {Xb : PointSpace kb Kb} (hXb : IsNormalVariety Xb) {Jb : IdealSheaf kb Kb} (hJ : IsCoherentIdeal Xb Jb) (w : LocalSeminorm kb Kb)
    {Rb : Subalgebra kb Kb} (hc : w.IsCentredAt Rb) (hex : ∃ R0 ∈ Xb, Dominates Rb R0) :
    0 ≤ idealNorm Xb Jb w ∧ ∀ g ∈ pullback Xb Jb Rb, g ∈ Rb ∧ w.v g ≤ idealNorm Xb Jb w := by
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hB (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hB)
  have hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := kb) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms kb hB)
  obtain ⟨R0, hR0, hd0⟩ := hex
  have hwc0 := ProductPullbackNormAndSncPrincipal.isCentredAt_of_dominates w hc hd0
  obtain ⟨T0, hT0f, hT0n, hT0R, hT0⟩ := ProductPullbackNormAndSncPrincipal.exists_finite_nonempty_spanIn_eq hV hXb hJ hR0
  obtain ⟨⟨g, -, hg⟩, -⟩ := hP.norm hXb hR0 hwc0 hT0f hT0n hT0R hT0
  have hS0 : 0 ≤ idealNorm Xb Jb w := by rw [hg]; exact w.nonneg g
  refine ⟨hS0, fun g hg => ProductPullbackNormAndSncPrincipal.mem_and_localSeminorm_le_of_mem_spanIn w hc ?_ _ hS0 ?_ g hg⟩
  · rintro f ⟨R1, hR1, hd, hf⟩
    obtain ⟨T, -, -, hTR, hT⟩ := ProductPullbackNormAndSncPrincipal.exists_finite_nonempty_spanIn_eq hV hXb hJ hR1
    have hwb := ProductPullbackNormAndSncPrincipal.isCentredAt_of_dominates w hc hd
    rw [hT] at hf
    exact hd.1 (ProductPullbackNormAndSncPrincipal.mem_and_localSeminorm_le_of_mem_spanIn _ hwb hTR 1 zero_le_one (fun s hs => (hwb.2 s (hTR hs)).1) f hf).1
  · rintro f ⟨R1, hR1, hd, hf⟩
    have hwb := ProductPullbackNormAndSncPrincipal.isCentredAt_of_dominates w hc hd
    obtain ⟨T, hTf, hTn, hTR, hT⟩ := ProductPullbackNormAndSncPrincipal.exists_finite_nonempty_spanIn_eq hV hXb hJ hR1
    exact (hP.norm hXb hR1 hwb hTf hTn hTR hT).2 f hf

theorem exists_mem_pullback_idealNorm_eq {Xb : PointSpace kb Kb} (hXb : IsNormalVariety Xb) {Jb : IdealSheaf kb Kb} (hJ : IsCoherentIdeal Xb Jb) (w : LocalSeminorm kb Kb)
    {Rb : Subalgebra kb Kb} (hc : w.IsCentredAt Rb) (hex : ∃ R0 ∈ Xb, Dominates Rb R0) :
    ∃ g ∈ pullback Xb Jb Rb, idealNorm Xb Jb w = w.v g := by
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hB (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hB)
  have hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := kb) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms kb hB)
  obtain ⟨R0, hR0, hd0⟩ := hex
  have hwc0 := ProductPullbackNormAndSncPrincipal.isCentredAt_of_dominates w hc hd0
  obtain ⟨T0, hT0f, hT0n, hT0R, hT0⟩ := ProductPullbackNormAndSncPrincipal.exists_finite_nonempty_spanIn_eq hV hXb hJ hR0
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := hP.norm hXb hR0 hwc0 hT0f hT0n hT0R hT0
  exact ⟨g, Submodule.subset_span ⟨R0, hR0, hd0, by rw [hT0]; exact Submodule.subset_span hgT⟩, hg⟩

theorem exists_dominates_of_mem_normalizedBlowup {Xb : PointSpace kb Kb} {Ib : IdealSheaf kb Kb} {Rb : Subalgebra kb Kb} (h : Rb ∈ normalizedBlowup Xb Ib) :
    ∃ R0 ∈ Xb, Dominates Rb R0 := by
  obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R, hR, hd⟩
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
variable {kb : Type u} [Field kb]

theorem seminorm_eq_fractionNorm_residueMap {Kb : Type u} [Field Kb] [Algebra kb Kb] (τ : TiltPoint Vp kb Kb) {f : Kb} (h : f ∈ τ.R) :
    τ.seminorm f = (fractionNorm Vp (τ.η ⟨f, h⟩) : ℝ) := by
  unfold TiltPoint.seminorm; rw [dif_pos h]

theorem isCentredAt_of_liesOver {Kb : Type u} [Field Kb] [Algebra kb Kb] {τ : TiltPoint Vp kb Kb} {w w' : LocalSeminorm kb Kb}
    (h : τ.LiesOver w) (h' : τ.LiesOver w') {R : Subalgebra kb Kb} (hc : w.IsCentredAt R) : w'.IsCentredAt R := by
  obtain ⟨hR, hv⟩ := h
  obtain ⟨hR', hv'⟩ := h'
  refine ⟨?_, fun f hf => ?_⟩
  · rw [hR', ← hR]; exact hc.1
  · rw [hv', ← hv]; exact hc.2 f hf

theorem idealNorm_eq_of_liesOver {Kb : Type u} [Field Kb] [Algebra kb Kb] {τ : TiltPoint Vp kb Kb} {w w' : LocalSeminorm kb Kb}
    (h : τ.LiesOver w) (h' : τ.LiesOver w') (W : PointSpace kb Kb) (J : IdealSheaf kb Kb) : idealNorm W J w = idealNorm W J w' :=
  ProductPullbackNormAndSncPrincipal.idealNorm_congr (h.1.trans h'.1.symm) (fun f => (h.2 f).trans (h'.2 f).symm)

theorem fractionNorm_zero : fractionNorm Vp 0 = 0 := (NormFunctionTransfer.fractionNorm_eq_zero_iff Vp 0).2 rfl

theorem fractionNorm_le_one_of_isUnitBallPoint {K : Type u} [Field K] [Algebra kb K] {π : IdealSheaf kb K} {R : Subalgebra kb K}
    {z : TiltPoint Vp kb K} {ψ : R →+* FractionRing O} (hψ : IsUnitBallPoint Vp π R z ψ) (hz1 : ∀ f ∈ R, z.seminorm f ≤ 1) (r : R) :
    (fractionNorm Vp (ψ r) : ℝ) ≤ 1 := by
  have hR := hψ.1
  have h1 := IsUnitBallPoint.fractionNorm_sub_residueMap_lt_one Vp hψ
  have e : ψ r = (ψ r - z.η (Subalgebra.inclusion hR r)) + z.η (Subalgebra.inclusion hR r) := by ring
  have hzv : (fractionNorm Vp (z.η (Subalgebra.inclusion hR r)) : ℝ) = z.seminorm r := (seminorm_eq_fractionNorm_residueMap z (hR r.2)).symm
  rw [e]
  have hadd := NormFunctionTransfer.fractionNorm_add_le_max Vp (ψ r - z.η (Subalgebra.inclusion hR r)) (z.η (Subalgebra.inclusion hR r))
  calc (fractionNorm Vp ((ψ r - z.η (Subalgebra.inclusion hR r)) + z.η (Subalgebra.inclusion hR r)) : ℝ)
      ≤ max (fractionNorm Vp (ψ r - z.η (Subalgebra.inclusion hR r)) : ℝ) (fractionNorm Vp (z.η (Subalgebra.inclusion hR r)) : ℝ) := by
        exact_mod_cast hadd
    _ ≤ 1 := max_le (h1 r).le (hzv ▸ hz1 r r.2)

theorem fractionNorm_le_of_mem_spanIn {K : Type u} [Field K] [Algebra kb K] {R : Subalgebra kb K} (ψ : R →+* FractionRing O)
    (hle : ∀ r : R, (fractionNorm Vp (ψ r) : ℝ) ≤ 1) {S : Set K} (hSR : S ⊆ R) (c : ℝ) (hc0 : 0 ≤ c)
    (hb : ∀ s (hs : s ∈ S), (fractionNorm Vp (ψ ⟨s, hSR hs⟩) : ℝ) ≤ c) :
    ∀ f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R S, ∃ hf : f ∈ R, (fractionNorm Vp (ψ ⟨f, hf⟩) : ℝ) ≤ c := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem y hy => exact ⟨hSR hy, hb y hy⟩
  | zero =>
    refine ⟨R.zero_mem, ?_⟩
    have e : (⟨0, R.zero_mem⟩ : R) = 0 := rfl
    rw [e, map_zero, fractionNorm_zero]; exact_mod_cast hc0
  | add y z _ _ ihy ihz =>
    obtain ⟨hy, ey⟩ := ihy
    obtain ⟨hz, ez⟩ := ihz
    refine ⟨R.add_mem hy hz, ?_⟩
    have e : (⟨y + z, R.add_mem hy hz⟩ : R) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
    rw [e, map_add]
    have hadd := NormFunctionTransfer.fractionNorm_add_le_max Vp (ψ ⟨y, hy⟩) (ψ ⟨z, hz⟩)
    calc (fractionNorm Vp (ψ ⟨y, hy⟩ + ψ ⟨z, hz⟩) : ℝ) ≤ max (fractionNorm Vp (ψ ⟨y, hy⟩) : ℝ) (fractionNorm Vp (ψ ⟨z, hz⟩) : ℝ) := by
          exact_mod_cast hadd
      _ ≤ c := max_le ey ez
  | smul a y _ ih =>
    obtain ⟨hy, ey⟩ := ih
    refine ⟨R.mul_mem a.2 hy, ?_⟩
    have e : (⟨a • y, R.mul_mem a.2 hy⟩ : R) = a * ⟨y, hy⟩ := rfl
    rw [e, map_mul, NormFunctionTransfer.fractionNorm_mul]
    push_cast
    have h1 := hle a
    have h0 : (0 : ℝ) ≤ fractionNorm Vp (ψ ⟨y, hy⟩) := NNReal.coe_nonneg _
    nlinarith
end

end IdealNormComparison

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
