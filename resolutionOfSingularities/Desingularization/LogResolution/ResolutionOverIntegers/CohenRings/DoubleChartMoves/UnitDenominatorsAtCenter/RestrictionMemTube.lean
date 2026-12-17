import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SeminormOfChartLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionInTube

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem mem_untiltTube_and_exists_isCenter (hC : UntiltFieldIsValued Vp) {l : ℕ} (F : EquivariantBoundaryVariety k K l) (U V : PointSpace k K) (hU : U = V)
    (hM : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) (hVar : IsNormalVariety U) (π' : IdealSheaf k K) (hπ' : π' = pullback U (pullback F.X F.π))
    {q : ℕ} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart q π' U) (P : UntiltPoint Vp k K tt) (hPV : P.R ∈ U) (hAP : ∀ a ∈ c.A, a ∈ P.R)
    (hA1 : ∀ a ∈ c.A, P.seminorm a ≤ 1) (hg0 : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) ≠ 0)
    (hg1 : P.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K) < 1) :
    P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F V ∧ ∃ R ∈ spec c.A, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := by
  subst hU hπ'
  set g : K := ((∏ i, c.xA i ^ c.C.α i : c.A) : K) with hg
  have hsp : P.R ∈ spec c.A := support_mem_spec_of_le hC hVar P hPV c.sub (fun a ha => hAP a ha)
  obtain ⟨R, hRsp, hcR, -⟩ := exists_isCenter_mem_spec hC P c.A (fun a ha => ⟨hAP a ha, hA1 a ha⟩)
  have hgP : g ∈ P.R := hAP _ (∏ i, c.xA i ^ c.C.α i).2
  have hgU : IsUnitIn P.R g := isUnitIn_support_of_seminorm_ne_zero hC P hgP hg0
  have h1' : (1 : K) ∈ pullback U (pullback F.X F.π) P.R := by
    rw [c.pi P.R hsp]
    change (1 : K) ∈ Submodule.span P.R {g}
    have := Submodule.smul_mem (Submodule.span P.R {g}) (⟨g⁻¹, hgU.2.2⟩ : P.R) (Submodule.subset_span rfl)
    have e : ((⟨g⁻¹, hgU.2.2⟩ : P.R) : K) * g = 1 := inv_mul_cancel₀ hgU.2.1
    rwa [Subalgebra.smul_def, smul_eq_mul, e] at this
  have h1 : (1 : K) ∈ pullback F.X F.π P.R := pullback_pullback_subset_pullback _ _ _ _ h1'
  obtain ⟨W, ⟨J, hJ, hWJ⟩, hVW⟩ := hM
  subst hWJ
  have := isLocalRing_support hC P
  obtain ⟨hPX, hP1⟩ := mem_space_of_mem_normalizedBlowup F hJ (hVW.1 hPV) h1
  have hRV : R ∈ U := c.sub hRsp
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_dominates P hcR hd₀
  refine ⟨⟨hPX, hP1, ⟨R, hRV, hcR⟩, ?_⟩, R, hRsp, hcR⟩
  refine lt_of_le_of_lt (csSup_le ⟨_, R₀, hR₀, hc₀, _, F.pπ R₀ hR₀, rfl⟩ ?_) hg1
  rintro t ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have e := eq_of_isCenter_of_isCenter hC F.var P hR₁ hR₀ hc₁ hc₀
  subst e
  have hfm : f ∈ pullback F.X F.π R := Submodule.subset_span ⟨R₁, hR₁, hd₀, hf⟩
  have hfm' := pullback_subset_pullback_pullback (W := U) (X := F.X) F.π hRV hfm
  rw [c.pi R hRsp] at hfm'
  exact seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) (Set.singleton_subset_iff.2 hgP)
    (seminorm_nonneg hC P g) (fun t ht => by rw [ht]) f hfm'

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem restrictionMemTube (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnderlyingPoint.RestrictionMemTube Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V L φ τ Ph j P hP
  obtain ⟨hStd, -, -, -, -, hL, -, hRestrictionInTube, hPV, hzc⟩ := hP
  obtain ⟨-, -, hFX, -, hFπ, -, -, -, -, -, -, hSH⟩ := hStd
  obtain ⟨-, -, -, hM⟩ := hSH
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨hAle, hg0, hg1⟩ := seminorm_le_one_and_monomial_ne_zero_and_lt_one hC L.doubleChart hL hRestrictionInTube hzc
  obtain ⟨hT, R, hR, hc⟩ := mem_untiltTube_and_exists_isCenter hC X'.F FV.X V hFX hM FV.var (pullback FV.X FV.π) (by rw [hFπ]) L.doubleChart.zc P
    (hFX ▸ hPV) hzc hAle hg0 hg1
  exact ⟨hT, R, hFX ▸ L.doubleChart.zc.sub hR, hc, by rw [L.hA]; exact hR⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.RestrictionInTube
