import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.LocalizationComap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem existsLocalRingDominatingCenters (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ExistsLocalRingDominatingCenters L L' := by
  intro _hac φ φ' hAg _hπ0 hπ1 P j' τ' _hP hl hU R hR hc
  have hψ' : ∀ b, restrictToTiltChartAlgebra L.doubleChart φ b = φ' (inclusionTiltChartAlgebra L'.doubleChart b) := fun b => hAg b _ _ rfl rfl
  let xb : TD.AAb := ∏ i, TD.XbA i ^ TD.α i
  have hxb : (xb : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i := by simp [xb]
  have hπL : Vp.v (φ L.doubleChart.D.πRb) < 1 := by
    rw [← inclusion_eq_uniformizer L.doubleChart xb hxb]
    show Vp.v (restrictToTiltChartAlgebra L.doubleChart φ xb) < 1
    rw [hψ', inclusion_eq_uniformizer L'.doubleChart xb hxb]
    exact hπ1
  obtain ⟨q, hqp, hq⟩ := exists_isPrime_mem_iff_v_lt_one L.doubleChart φ hπL
  have hloc : IsLocalRing ((localizationAt TD.AA q).comap TD.ι) := isLocalRing_comap _ _ (isUnit_or_isUnit_one_sub_of_mem_localization hqp)
  have hg : L.doubleChart.g ∉ q := denominator_not_mem L.doubleChart (restrictToTiltChartAlgebra L.doubleChart φ) φ (fun _ => rfl) q hq
  have hg' : L'.doubleChart.g ∉ q := denominator_not_mem L'.doubleChart (restrictToTiltChartAlgebra L.doubleChart φ) φ' hψ' q hq
  have hA : L.tauData.c.A ≤ (localizationAt TD.AA q).comap TD.ι := subalgebra_le_comap_localization L hg
  have hA' : L'.tauData.c.A ≤ (localizationAt TD.AA q).comap TD.ι := subalgebra_le_comap_localization L' hg'
  refine ⟨(localizationAt TD.AA q).comap TD.ι, hloc, ?_, ?_⟩
  · obtain ⟨p', hp', rfl⟩ := hR
    refine dominates_localization hA' hp' fun a => ?_
    have h1 : a ∈ p' ↔ ¬ IsUnitIn (localizationAt L'.tauData.c.A p') (a : KV) := by rw [isUnit_localization_iff hp', not_not]
    rw [h1, ← (hc.2 _ (le_localization _ _ a.2)).2]
    exact v_lt_one_iff_not_isUnit_comap L' (restrictToTiltChartAlgebra L.doubleChart φ) φ' hψ' hqp hq hg' hπ1 P j' τ' hl hU a
  · let f : L.tauData.c.A →+* (localizationAt TD.AA q).comap TD.ι := (Subalgebra.inclusion hA).toRingHom
    have hmax : (IsLocalRing.maximalIdeal ((localizationAt TD.AA q).comap TD.ι)).IsPrime :=
      (IsLocalRing.maximalIdeal.isMaximal _).isPrime
    have hpr : ((IsLocalRing.maximalIdeal ((localizationAt TD.AA q).comap TD.ι)).comap f).IsPrime :=
      Ideal.comap_isPrime f _
    refine ⟨localizationAt L.tauData.c.A ((IsLocalRing.maximalIdeal _).comap f), ⟨_, hpr, rfl⟩, dominates_localization hA hpr fun a => ?_⟩
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_coe_iff]
    rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift
