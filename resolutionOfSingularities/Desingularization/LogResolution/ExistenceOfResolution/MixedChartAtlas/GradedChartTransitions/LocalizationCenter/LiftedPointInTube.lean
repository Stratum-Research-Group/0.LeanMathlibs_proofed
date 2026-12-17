import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.LiftedPoint
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.NormalizedBlowupMembership
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.UntiltPointOfLift
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.LiftedPointInTube
section
open NNReal
universe u

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_mem_tube (hk : ∃ M : Submonoid ℤ, IsLocalization M k) {l : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K l) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K)
    (hM : ∃ W, F.IsBlowupModel W ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace V W) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) V) (j : c.S →+* WittVector p O)
    [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp (j (c.C.equation p)))] (τ : Fin c.n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp c.C j τ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (c.C.equation p))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube F V := by
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  let P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.untiltPointOfLift Vp c j hk hD
  show P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube F V
  have hsp : P.R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A := ⟨_, inferInstance, rfl⟩
  have hAP : ∀ a ∈ c.A, a ∈ P.R := fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.mem_liftedPoint_of_mem_chart hk c j hD ha
  have hv : ∀ s : c.S, P.seminorm ((c.σ s : c.A) : K) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (c.C.equation p)) (j s) := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.liftedPoint_seminorm hk c j hD
  have hA : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.chart_le_liftedPoint hk c j hD
  set mm : c.S := ∏ i, c.C.coord i ^ c.C.α i with hmm
  set g : K := ((c.σ mm : c.A) : K) with hg
  have hgP : g ∈ P.R := hAP _ (c.σ mm).2
  have hPg : P.seminorm g = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    rw [hv mm, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_map_prod_coord_pow_exponent Vp c.C hD j τ (fun i hi => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord Vp hL hD i hi)]
  have hg1 : P.seminorm g < 1 := by rw [hPg]; exact_mod_cast hL.2.2
  obtain ⟨W, ⟨J, hJ, hWJ⟩, hVW⟩ := hM
  subst hWJ
  have hgpos : P.seminorm g ≠ 0 := by
    rw [hPg]; exact NNReal.coe_ne_zero.2 (fun h0 => hL.2.1 (Vp.eq_zero _ h0))
  have hgU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R g := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_seminorm_ne_zero hC P hgP hgpos
  have h1 : (1 : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π P.R := by
    rw [c.pi P.R hsp]
    change (1 : K) ∈ Submodule.span P.R {g}
    have := Submodule.smul_mem (Submodule.span P.R {g}) (⟨g⁻¹, hgU.2.2⟩ : P.R) (Submodule.subset_span rfl)
    have e : ((⟨g⁻¹, hgU.2.2⟩ : P.R) : K) * g = 1 := inv_mul_cancel₀ hgU.2.1
    rwa [Subalgebra.smul_def, smul_eq_mul, e] at this
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isLocalRing_valuationSubalgebra hC P
  obtain ⟨hPX, hP1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.mem_variety_of_mem_normalizedBlowup F hJ (S := P.R) (hVW.1 (c.sub hsp)) h1
  have hAball : c.A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra hC P := fun a ha => hA a ha
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isLocalRing_ballSubalgebra hC P
  let q' : Ideal c.A := Ideal.comap (Subalgebra.inclusion hAball).toRingHom
    (IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra hC P))
  have hq' : q'.IsPrime := Ideal.IsPrime.comap _
  have hU1 : ∀ a : K, a ∈ P.R → P.seminorm a ≤ 1 → (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.ballSubalgebra hC P) a ↔ P.seminorm a = 1) := by
    intro a haP ha1
    constructor
    · intro hu
      have hb : a⁻¹ ∈ P.R ∧ P.seminorm a⁻¹ ≤ 1 := hu.2.2
      have hi := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_inv_mul hC P ⟨haP, hu.2.1, hb.1⟩
      have := hb.2
      nlinarith [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P a, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P a⁻¹]
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_ballSubalgebra hC P haP
  have hmem : ∀ a : c.A, a ∈ q' ↔ P.seminorm a < 1 := by
    intro a
    show (Subalgebra.inclusion hAball a) ∈ IsLocalRing.maximalIdeal _ ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_iff]
    change ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn _ (a : K) ↔ _
    rw [hU1 a (hA a a.2).1 (hA a a.2).2]
    exact ⟨fun h => lt_of_le_of_ne (hA a a.2).2 h, fun h h' => h.ne h'⟩
  let R : Subalgebra k K := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q'
  have hRsp : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A := ⟨q', hq', rfl⟩
  have hRV : R ∈ V := c.sub hRsp
  have hb1 : ∀ b : c.A, b ∉ q' → P.seminorm b = 1 := fun b hb =>
    le_antisymm (hA b b.2).2 (not_lt.1 fun h => hb ((hmem b).2 h))
  have hRP : R ≤ P.R := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A q' ≤ P.R
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAP x hx
    · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_of_seminorm_ne_zero hC P (hAP b b.2) (by rw [hb1 b hb]; exact one_ne_zero)).2.2
  have hle1 : ∀ f ∈ R, P.seminorm f ≤ 1 ∧ (P.seminorm f = 1 → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f) := by
    intro f hf
    obtain ⟨a, b, hb, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt c.A q' hq' f hf
    have hfa : P.seminorm f = P.seminorm a := by
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_mul hC P (hRP hf) (hAP b b.2)
      rw [e, hb1 b hb, mul_one] at this
      exact this.symm
    refine ⟨hfa ▸ (hA a a.2).2, fun hf1 => ?_⟩
    have ha : a ∉ q' := fun h => by have := (hmem a).1 h; rw [← hfa, hf1] at this; exact lt_irrefl _ this
    have hf0 : f ≠ 0 := fun h => by rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_zero hC P] at hf1; exact zero_ne_one hf1
    have hb0 : (b : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
    refine ⟨hf, hf0, ?_⟩
    have ex : f⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm f⁻¹, ← mul_assoc, mul_inv_cancel₀ hb0, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt c.A q' ha)
  have hcR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R := by
    refine ⟨hRP, fun f hf => ⟨(hle1 f hf).1, fun hlt hU => ?_, fun hnU => ?_⟩⟩
    · have hi := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_inv_mul hC P (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isUnitIn_mono hRP hU)
      have h2 := (hle1 _ hU.2.2).1
      nlinarith [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P f, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P f⁻¹]
    · by_contra h
      exact hnU ((hle1 f hf).2 (le_antisymm (hle1 f hf).1 (not_lt.1 h)))
  obtain ⟨R₀, hR₀, hd₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.exists_dominated_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.isCenterOf_of_dominates P hcR hd₀
  refine ⟨hPX, hP1, ⟨R, hRV, hcR⟩, ?_⟩
  refine lt_of_le_of_lt (csSup_le ⟨_, R₀, hR₀, hc₀, _, F.pπ R₀ hR₀, rfl⟩ ?_) hg1
  rintro t ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.center_unique hC F.var P hR₁ hR₀ hc₁ hc₀
  subst e
  have hfm : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R := Submodule.subset_span ⟨R₁, hR₁, hd₀, hf⟩
  rw [c.pi R hRsp] at hfm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_le_of_mem_spanIn hC P hRP (fun f hf => (hle1 f hf).1) (Set.singleton_subset_iff.2 hgP)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_nonneg hC P g) (fun t ht => by rw [ht]) f hfm

end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LocalizationCenter.LiftedPointInTube
