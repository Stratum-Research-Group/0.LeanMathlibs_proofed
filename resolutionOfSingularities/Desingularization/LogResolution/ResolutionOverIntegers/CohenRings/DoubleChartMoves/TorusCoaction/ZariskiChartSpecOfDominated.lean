import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.UntiltCenterPredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DominatingValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators


namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Domination

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.Domination.mem_spec_of_dominates {W : PointSpace k K} (hW : IsNormalVariety W) {S : Subalgebra k K} [IsLocalRing S]
    {A : Subalgebra k K} (hAW : spec A ⊆ W) (hAS : A ≤ S) {R : Subalgebra k K} (hR : R ∈ W)
    (dR : Dominates S R) : R ∈ spec A := by
  let φ : A →+* S := (Subalgebra.inclusion hAS).toRingHom
  let q : Ideal A := Ideal.comap φ (IsLocalRing.maximalIdeal S)
  have hq : q.IsPrime := Ideal.comap_isPrime φ _
  have hmem : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn S (a : K) := by
    intro a
    change φ a ∈ IsLocalRing.maximalIdeal S ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_iff_isUnit (φ a)]
    rfl
  have hle : localizationAt A q ≤ S := by
    unfold localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAS hx
    · exact (not_not.1 (mt (hmem b).2 hb)).2.2
  have hdom : Dominates S (localizationAt A q) := by
    refine ⟨hle, ?_⟩
    rintro x ⟨hx, hnu⟩
    refine ⟨hle hx, fun hu => hnu ?_⟩
    obtain ⟨a, b, hb, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt A q hq x hx
    have hbu : IsUnitIn S (b : K) := not_not.1 (mt (hmem b).2 hb)
    have hau : IsUnitIn S (a : K) := by rw [← e]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_mul hu hbu
    have ha : a ∉ q := fun h => (hmem a).1 h hau
    refine ⟨hx, hu.2.1, ?_⟩
    have ex : x⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm x⁻¹, ← mul_assoc, mul_inv_cancel₀ hbu.2.1, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt A q ha)
  exact ⟨q, hq, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.eq_of_dominates_of_mem hW hR (hAW ⟨q, hq, rfl⟩) dR hdom⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.Domination.isLocalRing_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalRing R := by
  obtain ⟨A, -, ⟨q, hq, rfl⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isNormalAffineChart_mem_spec hW hR
  exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt hq

variable {K₂ : Type u} [Field K₂] [Algebra k K₂]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.Domination.isLocalRing_comap (ι : K →ₐ[k] K₂) (R : Subalgebra k K₂) [IsLocalRing R] :
    IsLocalRing (Subalgebra.comap ι R) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
  have key : ∀ y : Subalgebra.comap ι R, IsUnit (⟨ι y, y.2⟩ : R) → IsUnit y := by
    intro y hy
    have h := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_iff_isUnit (R := R) ⟨ι y, y.2⟩).2 hy
    have hne : (y : K) ≠ 0 := fun h0 => h.2.1 (by simp [h0])
    refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.isUnitIn_iff_isUnit y).1 ⟨y.2, hne, ?_⟩
    change ι (y : K)⁻¹ ∈ R
    rw [map_inv₀]; exact h.2.2
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (⟨ι x, x.2⟩ : R) with h | h
  · exact Or.inl (key x h)
  · refine Or.inr (key _ ?_)
    convert h using 1
    ext; simp

end Domination

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter.memZariskiChartSpecOfDominated (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] :
    MemZariskiChartSpecOfDominated Vp Λ kb := by
  intro red mt t KV _ _ _ j F FV V TD ek CD hstd z hz R hR h1 h2
  have hXV : FV.X = V := hstd.2.2.2.1
  have hV : IsNormalVariety V := hXV ▸ FV.var
  have hAW : spec CD.zc.A ⊆ V := hXV ▸ CD.zc.sub
  have hB₀D : CD.P.B₀ ≤ CD.D.R := by
    rw [CD.P.hR]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAR : ∀ a ∈ CD.zc.A, TD.ι a ∈ R := by
    intro a ha
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hR (hB₀D ?_)
    rw [CD.P.hB₀]
    exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, trivial, rfl⟩)))
  have : IsLocalRing R := by
    obtain ⟨q, hq, rfl⟩ := hR
    exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt hq
  have := Domination.isLocalRing_comap TD.ι R
  have dz : Dominates (Subalgebra.comap TD.ι R) z := by
    refine ⟨fun x hx => h1 x hx, fun x hx => ⟨h1 x hx.1, fun hu => (h2 x hx).2 ?_⟩⟩
    refine ⟨h1 x hx.1, (map_ne_zero TD.ι).2 hu.2.1, ?_⟩
    have h3 : TD.ι x⁻¹ ∈ R := hu.2.2
    rwa [map_inv₀] at h3
  have hzA : z ∈ spec CD.zc.A := Domination.mem_spec_of_dominates hV hAW (fun a ha => hAR a ha) hz dz
  refine ⟨hzA, fun S hS hzS => ?_⟩
  have := Domination.isLocalRing_of_mem hV hS
  exact Domination.mem_spec_of_dominates hV hAW ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.le_of_mem_spec hzA).trans hzS) hS ⟨le_rfl, subset_rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
