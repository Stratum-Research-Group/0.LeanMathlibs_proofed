import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BoundaryUntiltPointLifts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AwayPullbackSpan
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.ChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ChartLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartLiftAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ZariskiChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.BallBounds IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (frameBoundaryIdeal)

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 800000 in
theorem existsChartLiftAtCenter_of_chartPointExtendsAlongChartMap (hZ : ExistsZariskiChartAt Λ) (hX : ChartPointExtendsAlongChartMap.{u}) (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) :
    ExistsChartLiftAtCenter Λ p κ red s t φ Vp F := by
  intro hB hinj hFp hsc hAC W W₀ hWW₀ hsnc P hP R hRW hc
  have : FaithfulSMul Λ K := (faithfulSMul_iff_algebraMap_injective Λ K).2 hinj
  have hBs : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hB
  have hI : IdealSheafProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.idealSheafProperties_of_frobeniusLiftBase hB
  obtain ⟨R0, hR0X, hdom⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.SncPrincipalDomination.exists_dominates_of_isStrictNormalCrossingsPrincipal F (hsnc R hRW)
  obtain ⟨⟨hPX, hP1, -, -⟩, hlt⟩ := hP
  obtain ⟨normalChart, hA0, hRA0, -⟩ := hWW₀.2 R hRW
  have hRloc : IsLocalSubalgebra R := (hBs.spec_iff.1 hRA0).1
  have hpullR : pullback F.X F.π R = spanIn R (F.π R0) := hI.pull_at F.var hR0X hRloc hdom
  let w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  have hv1 : P.seminorm 1 = 1 := w.one
  have hR0R : ∀ f ∈ F.π R0, f ∈ R0 := fun f hf => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR0X hf
  have hc0 : IsCenter P R0 := by
    refine ⟨hdom.1.trans hc.1, fun f hf => ⟨(hc.2 f (hdom.1 hf)).1, ?_⟩⟩
    constructor
    · intro hlt1 hu
      exact ((hc.2 f (hdom.1 hf)).2.1 hlt1) ⟨hdom.1 hf, hu.2.1, hdom.1 hu.2.2⟩
    · intro hnu
      exact (hc.2 f (hdom.1 hf)).2.2 (hdom.2 ⟨hf, hnu⟩).2
  have hbdd : BddAbove {r | ∃ R' ∈ F.X, IsCenter P R' ∧ ∃ f ∈ F.π R', r = P.seminorm f} :=
    ⟨1, by rintro r ⟨R', hR', hcR, f, hf, rfl⟩; exact (hcR.2 f (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal F.var F.idl hR' hf)).1⟩
  have hnonU : ∀ f ∈ F.π R0, f ∈ R ∧ ¬ IsUnitIn R f := by
    intro f hf
    have hle : P.seminorm f ≤ untiltIdealNorm F.X F.π P := le_csSup hbdd ⟨R0, hR0X, hc0, f, hf, rfl⟩
    have hnu0 : ¬ IsUnitIn R0 f := (hc0.2 f (hR0R f hf)).2.1 (lt_of_le_of_lt hle hlt)
    exact hdom.2 ⟨hR0R f hf, hnu0⟩
  have : IsLocalRing R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 hRloc
  have h1 : (1 : K) ∉ pullback F.X F.π R := by
    intro h
    rw [hpullR] at h
    have hsp : Submodule.span R (F.π R0) ≤ Submodule.map (Algebra.linearMap R K) (maximalIdeal R : Submodule R R) := by
      refine Submodule.span_le.2 (fun f hf => ?_)
      obtain ⟨hfR, hfu⟩ := hnonU f hf
      refine Submodule.mem_map.2 ⟨⟨f, hfR⟩, ?_, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact fun hu => hfu ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_coe_iff _).2 hu)
    obtain ⟨y, hy, hy1⟩ := Submodule.mem_map.1 (hsp h)
    have : y = 1 := Subtype.ext (by rw [OneMemClass.coe_one, ← hy1]; rfl)
    rw [this, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy
    exact hy isUnit_one
  obtain ⟨c₀, hc₀, -⟩ := hZ p κ red e m s t φ hB K j F W₀ W R hFp hsc hWW₀ hRW ⟨R0, hR0X, hdom⟩ (hsnc R hRW) h1
  set mm : K := (((∏ i, c₀.xA i ^ c₀.C.α i : c₀.A)) : K) with hm
  have hpi : pullback F.X F.π R = spanIn R {mm} := c₀.pi R hc₀
  have hmR : mm ∈ R := le_of_mem_spec hc₀ (∏ i, c₀.xA i ^ c₀.C.α i : c₀.A).2
  have hlt1 : P.seminorm mm < 1 := (hc.2 mm hmR).2.2 fun hu => h1 (by
    rw [hpi]; exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.2 ⟨mm⁻¹, hu.2.2, (inv_mul_cancel₀ hu.2.1).symm⟩)
  have hR0P : R0 ≤ P.R := hdom.1.trans hc.1
  have hπP : F.π P.R = spanIn P.R (F.π R0) := hI.gen F.var F.idl hR0X hPX hR0P
  have hsub : F.π R0 ⊆ spanIn R {mm} := by
    rw [← hpi, hpullR]; exact Submodule.subset_span
  have hspP : spanIn P.R (F.π R0) ⊆ spanIn P.R {mm} := by
    intro y hy
    refine (Submodule.span_le.2 (fun f hf => ?_)) (show y ∈ Submodule.span P.R (F.π R0) from hy)
    obtain ⟨e, he, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.1 (hsub hf)
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.2 ⟨e, hc.1 he, rfl⟩
  obtain ⟨e, heP, he1⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.mem_spanIn_singleton.1 (hspP (hπP ▸ hP1))
  have hmP : mm ∈ P.R := hc.1 hmR
  have hmul : P.seminorm (e * mm) = P.seminorm e * P.seminorm mm := w.mul e heP mm hmP
  rw [← he1, hv1] at hmul
  have hpos : 0 < P.seminorm mm := by
    rcases (w.nonneg mm).lt_or_eq with h | h
    · exact h
    · exfalso
      change 0 = P.seminorm mm at h
      rw [← h, mul_zero] at hmul
      exact one_ne_zero hmul
  obtain ⟨jj, τ, hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ChartLiftSupremum.exists_isChartLift_of_pos_of_lt_one hX hAC (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) c₀ P R hc hc₀ hpos hlt1
  exact ⟨c₀, jj, τ, hc₀, hl⟩
end

theorem selfLiftForAllFrames_of_chartPointExtendsAlongChartMap (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hZ : ExistsZariskiChartAt Λ)
    (hX : ChartPointExtendsAlongChartMap.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.FrameSelfLift.SelfLiftForAllFrames Λ p κ red s t φ :=
  fun _ _ _ _ F _ _ _ _ Vp => existsChartLiftAtCenter_of_chartPointExtendsAlongChartMap hZ hX Vp F

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
