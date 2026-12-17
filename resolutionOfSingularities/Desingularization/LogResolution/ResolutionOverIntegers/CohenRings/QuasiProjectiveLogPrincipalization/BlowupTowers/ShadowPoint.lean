import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormConstancyOnUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UnitBallTransitivity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CoherentNormsInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace PointShadow
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint (le_of_mem_spec spanIn_subset_of_subset spanIn_mono_left one_mem_spanIn_of_isUnitIn isUnitIn_mul isUnitIn_mono dominates_trans dominates_refl
  exists_dominates_of_mem_normalizedBlowup idealSheaf_subset_of_isOpenSubspace spanIn_spanIn isUnitIn_pow frameBoundaryIdeal_subset)

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} [FaithfulSMul Λ K] {mt : ℕ} {t : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.eval_ne_zero_iff_isUnitIn (Q : UntiltPoint Vp Λ K t) (x : Q.R) : Q.η x ≠ 0 ↔ IsUnitIn Q.R (x : K) := by
  rw [Ne, Q.ker]; exact not_not

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.vanishingPrime (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) : Ideal R :=
  RingHom.ker (Q.η.comp (Subalgebra.inclusion h))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.notMem_vanishingPrime_iff_isUnitIn (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) (x : R) :
    x ∉ vanishingPrime Q h ↔ IsUnitIn Q.R (x : K) := by
  rw [vanishingPrime, RingHom.mem_ker]
  exact eval_ne_zero_iff_isUnitIn Q (Subalgebra.inclusion h x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.vanishingPrime_isPrime (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) : (vanishingPrime Q h).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    rw [notMem_vanishingPrime_iff_isUnitIn]
    exact ⟨Q.R.one_mem, one_ne_zero, by simp [Q.R.one_mem]⟩
  · intro x y hxy
    by_contra hc
    rw [not_or, notMem_vanishingPrime_iff_isUnitIn, notMem_vanishingPrime_iff_isUnitIn] at hc
    have := isUnitIn_mul hc.1 hc.2
    exact (notMem_vanishingPrime_iff_isUnitIn Q h (x * y)).2 (by push_cast; exact this) hxy

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.localizedSupport (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) : Subalgebra Λ K := localizationAt R (vanishingPrime Q h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.le_localizedSupport (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) : R ≤ localizedSupport Q h :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.localizedSupport_le_support (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) : localizedSupport Q h ≤ Q.R := by
  unfold localizedSupport localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro _ (hx | ⟨b, hb, rfl⟩)
  · exact h hx
  · exact ((notMem_vanishingPrime_iff_isUnitIn Q h b).1 hb).2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isUnitIn_support_iff_isUnitIn_localizedSupport (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) {x : K} (hx : x ∈ localizedSupport Q h) :
    IsUnitIn Q.R x ↔ IsUnitIn (localizedSupport Q h) x := by
  constructor
  · intro hu
    obtain ⟨a, b, hb, rfl⟩ := (SeparatedLocalization.mem_localizationAt_iff (vanishingPrime_isPrime Q h)).1 hx
    have hbU : IsUnitIn Q.R (b : K) := (notMem_vanishingPrime_iff_isUnitIn Q h b).1 hb
    have hb0 : (b : K) ≠ 0 := hbU.2.1
    have ha : IsUnitIn Q.R (a : K) := by
      have := isUnitIn_mul hu hbU
      rwa [div_mul_cancel₀ _ hb0] at this
    have haR : IsUnitIn (localizedSupport Q h) (a : K) := SeparatedLocalization.isUnitIn_localizationAt_of_notMem ((notMem_vanishingPrime_iff_isUnitIn Q h a).2 ha)
    refine ⟨hx, hu.2.1, ?_⟩
    rw [inv_div, div_eq_mul_inv]
    exact (localizedSupport Q h).mul_mem (le_localizedSupport Q h b.2) haR.2.2
  · exact isUnitIn_mono (localizedSupport_le_support Q h)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.shadow (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) : UntiltPoint Vp Λ K t where
  ξ := Q.ξ
  dist := Q.dist
  R := localizedSupport Q h
  η := Q.η.comp (Subalgebra.inclusion (localizedSupport_le_support Q h))
  ker := fun x => by
    show Q.η (Subalgebra.inclusion (localizedSupport_le_support Q h) x) = 0 ↔ _
    rw [Q.ker]
    exact not_congr (isUnitIn_support_iff_isUnitIn_localizedSupport Q h x.2)
  adm i := by
    show untiltFieldNorm Vp Q.ξ (Q.η (Subalgebra.inclusion (localizedSupport_le_support Q h) (algebraMap Λ (localizedSupport Q h) (t i)))) < 1
    rw [AlgHom.commutes]; exact Q.adm i
  bdd c := by
    show untiltFieldNorm Vp Q.ξ (Q.η (Subalgebra.inclusion (localizedSupport_le_support Q h) (algebraMap Λ (localizedSupport Q h) c))) ≤ 1
    rw [AlgHom.commutes]; exact Q.bdd c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.shadow_support (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) : (shadow Q h).R = localizedSupport Q h := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.shadow_seminorm (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) {f : K} (hf : f ∈ localizedSupport Q h) :
    (shadow Q h).seminorm f = Q.seminorm f := by
  unfold UntiltPoint.seminorm
  rw [dif_pos (show f ∈ (shadow Q h).R from hf), dif_pos (localizedSupport_le_support Q h hf)]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.shadow_eval (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) {f : K} (hf : f ∈ localizedSupport Q h) :
    (shadow Q h).η ⟨f, hf⟩ = Q.η ⟨f, localizedSupport_le_support Q h hf⟩ := rfl

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_of_dominates {Q : UntiltPoint Vp Λ K t} {R R0 : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) (hd : Dominates R R0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R0 := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu; exact hn (isUnitIn_mono hd.1 hu)
  · intro hn hu
    have : f ∈ nonUnitsIn R0 := ⟨hf, hn⟩
    exact (hd.2 this).2 hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_shadow_iff (Q : UntiltPoint Vp Λ K t) {R : Subalgebra Λ K} (h : R ≤ Q.R) {R0 : Subalgebra Λ K}
    (h0 : R0 ≤ localizedSupport Q h) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (shadow Q h) R0 ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R0 := by
  constructor
  · rintro ⟨-, h2⟩
    exact ⟨h0.trans (localizedSupport_le_support Q h), fun f hf => by rw [← shadow_seminorm Q h (h0 hf)]; exact h2 f hf⟩
  · rintro ⟨-, h2⟩
    exact ⟨h0, fun f hf => by rw [shadow_seminorm Q h (h0 hf)]; exact h2 f hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_localSeminorm_eq (Q : UntiltPoint Vp Λ K t) : ∃ w : LocalSeminorm Λ K, w.R = Q.R ∧ ∀ f, w.v f = Q.seminorm f :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t K p O Vp (untiltFieldIsValued_of_untiltNormIsValuation Vp (ChartDistanceProperties.untiltNormIsValuation Vp)) Q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenteredAt_iff_isCenter {Q : UntiltPoint Vp Λ K t} {w : LocalSeminorm Λ K} (hw : w.R = Q.R ∧ ∀ f, w.v f = Q.seminorm f) (R0 : Subalgebra Λ K) :
    w.IsCentredAt R0 ↔ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R0 := by
  unfold LocalSeminorm.IsCentredAt Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter; rw [hw.1]; simp only [hw.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.untiltIdealNorm_eq_idealNorm {Q : UntiltPoint Vp Λ K t} {w : LocalSeminorm Λ K} (hw : w.R = Q.R ∧ ∀ f, w.v f = Q.seminorm f) (W : PointSpace Λ K)
    (J : IdealSheaf Λ K) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J Q = idealNorm W J w := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm idealNorm; simp only [isCenteredAt_iff_isCenter hw, hw.2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.isCenter_unique (hp : ValuativePointProperties Λ) {W : PointSpace Λ K} (hW : IsNormalVariety W) {Q : UntiltPoint Vp Λ K t} {R0 R1 : Subalgebra Λ K}
    (h0 : R0 ∈ W) (h1 : R1 ∈ W) (c0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R0) (c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R1) : R0 = R1 := by
  obtain ⟨w, hw⟩ := exists_localSeminorm_eq Q
  exact hp.cen_uniq hW h0 h1 ((isCenteredAt_iff_isCenter hw R0).2 c0) ((isCenteredAt_iff_isCenter hw R1).2 c1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_eval_ne_zero_of_isCloseToTeichmuller {Q : UntiltPoint Vp Λ K t} {m : K} {b : O} (hs : IsCloseToTeichmuller Q m b) :
    ∃ hm : m ∈ Q.R, Q.η ⟨m, hm⟩ ≠ 0 := by
  obtain ⟨hm, hlt⟩ := hs
  refine ⟨hm, fun h0 => ?_⟩
  have hN := ChartDistanceProperties.untiltNormIsValuation Vp Q.ξ Q.dist
  obtain ⟨h1, -, -, -, -, halg, -⟩ := untiltFieldIsValued_of_untiltNormIsValuation Vp (ChartDistanceProperties.untiltNormIsValuation Vp) Q.ξ Q.dist
  have hneg : untiltNorm Vp Q.ξ (-(WittVector.teichmuller p b)) = Vp.v b := by
    rw [neg_eq_neg_one_mul, hN.2.1, hN.2.2.2.2.2.2.2.2.2.1 _ isUnit_one.neg, one_mul, hN.1]
  have e : (0 : UntiltField Vp Q.ξ) - algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p b)) =
      algebraMap (UntiltRing Vp Q.ξ) (UntiltField Vp Q.ξ) (Ideal.Quotient.mk _ (-(WittVector.teichmuller p b))) := by
    rw [zero_sub, map_neg, map_neg]
  rw [h0, e, halg, h1, hneg] at hlt
  exact lt_irrefl _ hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.inUnitBall_shadow_of_inIntrinsicUnitBall {π : IdealSheaf Λ K} {W : PointSpace Λ K} {P Q : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (hR : R ∈ W)
    (hU : InIntrinsicUnitBall π R P Q) : InUnitBall π W P (shadow Q hU.1.2.1.1) := by
  obtain ⟨hSG, ⟨ηP, ηQ, h1, h2, hN⟩, hmon⟩ := hU
  refine ⟨R, hR, ⟨hSG.1, (isCenter_shadow_iff Q _ (le_localizedSupport Q _)).2 hSG.2.1, ?_⟩, ⟨ηP, ηQ, h1, ?_, hN⟩, ?_⟩
  · intro f hP hQ hfR a ha
    exact hSG.2.2 f hP (localizedSupport_le_support Q _ hQ) hfR a ha
  · intro x hx
    exact h2 x (localizedSupport_le_support Q _ hx)
  · intro m hm hP hQ
    exact hmon m hm hP (localizedSupport_le_support Q _ hQ)

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_shadow_mem_boundaryPoints_inUnitBall (hv : VarietyProperties Λ) (hp : ValuativePointProperties Λ) (hm : ModelProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {W' V' : PointSpace Λ K}
    (hW' : F.IsBlowupModel W') (hV'W' : V' ⊆ W') (hXdom : ∀ S ∈ V', ∃ R2 ∈ F.X, Dominates S R2)
    (hsnc : ∀ R ∈ V', IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R) (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V') (Q : UntiltPoint Vp Λ K t)
    (hPQ : InUnitBall (frameBoundaryIdeal F) V' P Q) :
    ∃ R ∈ V', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R ∧ ∃ h : R ≤ Q.R, shadow Q h ∈ boundaryPoints (Vp := Vp) (t := t) F V' ∧
      InUnitBall (frameBoundaryIdeal F) V' P (shadow Q h) := by
  obtain ⟨R, hRV', hU⟩ := hPQ
  have hSG := hU.1
  have h : R ≤ Q.R := hSG.2.1.1
  refine ⟨R, hRV', hSG.2.1, h, ?_, inUnitBall_shadow_of_inIntrinsicUnitBall hRV' hU⟩
  obtain ⟨hW'var, -, -, hQπ, -, hZ⟩ := hm.var hW'
  obtain ⟨⟨C, -⟩, -⟩ := hsnc R hRV'
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  set m0 : K := ((∏ i, C.e i ^ a₀ i : Kˣ) : K) with hm0def
  have hm0R : m0 ∈ R := C.mem a₀ ha₀
  have hm0 : m0 ∈ boundaryMonoid (frameBoundaryIdeal F) R := by
    refine ⟨hm0R, Units.ne_zero _, fun f hf => ?_⟩
    have : f ∈ radicalIn R (frameBoundaryIdeal F R) := ⟨frameBoundaryIdeal_subset hv F R hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
    rwa [hrad] at this
  obtain ⟨c, -, -, hcQ⟩ := hU.2.2 m0 hm0 (hSG.1.1 hm0R) (h hm0R)
  have hsQ : IsCloseToTeichmuller Q m0 c := ⟨h hm0R, hcQ⟩
  obtain ⟨hm0Q, hne⟩ := exists_eval_ne_zero_of_isCloseToTeichmuller hsQ
  have hnq : (⟨m0, hm0R⟩ : R) ∉ vanishingPrime Q h := (notMem_vanishingPrime_iff_isUnitIn Q h _).2 ((eval_ne_zero_iff_isUnitIn Q ⟨m0, hm0Q⟩).1 hne)
  have hm0U : IsUnitIn (localizedSupport Q h) m0 := SeparatedLocalization.isUnitIn_localizationAt_of_notMem hnq
  obtain ⟨-, n, hn⟩ : m0 ∈ radicalIn R (frameBoundaryIdeal F R) := by
    rw [hrad]; exact ⟨hm0R, 1, by rw [pow_one]; exact Submodule.subset_span (Set.mem_singleton _)⟩
  have hRW' : R ∈ W' := hV'W' hRV'
  have hRRW' : localizedSupport Q h ∈ W' := ((hv.gen hW'var hRW').1 ⟨vanishingPrime Q h, vanishingPrime_isPrime Q h, rfl⟩).1
  obtain ⟨A, hA, hRA, hAW'⟩ := hv.pt hW'var hRW'
  obtain ⟨S, -, -, -, hS⟩ := hQπ.1 A hA hAW'
  have hRRA : localizedSupport Q h ∈ spec A := hv.chart_mem hW'var hAW' hRRW' ((le_of_mem_spec hRA).trans (le_localizedSupport Q h))
  have hpow : m0 ^ n ∈ frameBoundaryIdeal F (localizedSupport Q h) := by
    show m0 ^ n ∈ pullback F.X F.π (localizedSupport Q h)
    change m0 ^ n ∈ spanIn R (pullback F.X F.π R) at hn
    rw [hS _ hRRA]
    rw [hS R hRA, spanIn_spanIn] at hn
    exact spanIn_mono_left (le_localizedSupport Q h) S hn
  have h1 : (1 : K) ∈ frameBoundaryIdeal F (localizedSupport Q h) := one_mem_spanIn_of_isUnitIn hpow (isUnitIn_pow hm0U n)
  obtain ⟨hRRX, h1π⟩ := (hZ (localizedSupport Q h)).1 ⟨hRRW', h1⟩
  have cQ0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (shadow Q h) R := (isCenter_shadow_iff Q h (le_localizedSupport Q h)).2 hSG.2.1
  have hlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π (shadow Q h) < 1 := by
    obtain ⟨R2, hR2X, hdR2⟩ := hXdom R hRV'
    have c0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter (shadow Q h) R2 := isCenter_of_dominates cQ0 hdR2
    have cP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R2 := isCenter_of_dominates hSG.1 hdR2
    obtain ⟨A2, hA2, hR2A2, hA2X⟩ := hv.pt F.var hR2X
    obtain ⟨S2, hS2fin, hS2A, ⟨f0, hf0S, -⟩, hS2⟩ := F.idl A2 hA2 hA2X
    have hS2R2 : S2 ⊆ R2 := hS2A.trans (le_of_mem_spec hR2A2)
    obtain ⟨w0, hw0⟩ := exists_localSeminorm_eq (shadow Q h)
    obtain ⟨wP, hwP⟩ := exists_localSeminorm_eq P
    obtain ⟨⟨s, hsS, hsv⟩, -⟩ := hp.norm F.var hR2X ((isCenteredAt_iff_isCenter hw0 R2).2 c0) hS2fin ⟨f0, hf0S⟩ hS2R2 (hS2 R2 hR2A2)
    have hPs := (hp.norm F.var hR2X ((isCenteredAt_iff_isCenter hwP R2).2 cP) hS2fin ⟨f0, hf0S⟩ hS2R2 (hS2 R2 hR2A2)).2 s
      (by rw [hS2 R2 hR2A2]; exact Submodule.subset_span hsS)
    rw [← untiltIdealNorm_eq_idealNorm hwP, hwP.2] at hPs
    have hsR2 : s ∈ R2 := hS2R2 hsS
    have hPlt : P.seminorm s < 1 := lt_of_le_of_lt hPs hP.2
    have hnu2 : ¬ IsUnitIn R2 s := ((cP.2 s hsR2).2).1 hPlt
    have hnu : ¬ IsUnitIn R s := (hdR2.2 ⟨hsR2, hnu2⟩).2
    have hQlt : Q.seminorm s < 1 := ((hSG.2.1.2 s (hdR2.1 hsR2)).2).2 hnu
    rw [untiltIdealNorm_eq_idealNorm hw0, hsv, hw0.2, shadow_seminorm Q h (le_localizedSupport Q h (hdR2.1 hsR2))]
    exact hQlt
  exact ⟨⟨hRRX, h1π, ⟨R, hRV', cQ0⟩, hlt⟩, hlt⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.untiltIdealNorm_shadow (hp : ValuativePointProperties Λ) {V W0 : PointSpace Λ K} (hW0 : IsNormalVariety W0) (hVW : V ⊆ W0) {J : IdealSheaf Λ K}
    (hJ : ∀ R0 ∈ V, J R0 ⊆ R0) {Q : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (h : R ≤ Q.R) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R)
    {R1 : Subalgebra Λ K} (hR1 : R1 ∈ V) (hd : Dominates R R1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J (shadow Q h) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R0, hR0, c0, f, hf, rfl⟩
    have hle : R0 ≤ localizedSupport Q h := c0.1
    exact ⟨R0, hR0, (isCenter_shadow_iff Q h hle).1 c0, f, hf, shadow_seminorm Q h (hle (hJ R0 hR0 hf))⟩
  · rintro ⟨R0, hR0, c0, f, hf, rfl⟩
    have c1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R1 := isCenter_of_dominates hc hd
    obtain rfl := isCenter_unique hp hW0 (hVW hR0) (hVW hR1) c0 c1
    have hle : R0 ≤ localizedSupport Q h := hd.1.trans (le_localizedSupport Q h)
    exact ⟨R0, hR0, (isCenter_shadow_iff Q h hle).2 c0, f, hf, (shadow_seminorm Q h (hle (hJ R0 hR0 hf))).symm⟩

end
end PointShadow

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {mt : ℕ} (t : Fin mt → Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsTubePointSameCoherentNormsInUnitBall_of_properties (Vp : PerfectCompleteValuation p O) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (eqv : PointSpace Λ K → Prop)
    (hv : VarietyProperties Λ) (hp : ValuativePointProperties Λ) (hm : ModelProperties Λ) : ExistsTubePointSameCoherentNormsInUnitBall Vp t F eqv := by
  intro _hac V T r₀ hW P hP Q hPQ
  obtain ⟨⟨W0, hW0, hVW0⟩, hsnc, -⟩ := hW
  obtain ⟨hW0var, -⟩ := hm.var hW0
  have hXdom : ∀ S ∈ V, ∃ R2 ∈ F.X, Dominates S R2 := by
    obtain ⟨J0, -, hJ0⟩ := hW0
    intro S hS
    have h := hVW0.1 hS
    rw [hJ0] at h
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.exists_dominates_of_mem_normalizedBlowup h
  obtain ⟨R, hRV, cQ, h, hpts, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_shadow_mem_boundaryPoints_inUnitBall hv hp hm F hW0 hVW0.1 hXdom hsnc P hP Q hPQ
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.shadow Q h, hpts, hD, fun J hJ =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.untiltIdealNorm_shadow hp hW0var hVW0.1 (fun R0 hR0 => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.idealSheaf_subset_of_isOpenSubspace hVW0 hJ hR0) h cQ hRV (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.dominates_refl R)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsTubePointSameAdmissibleNormsOnBlowup_of_properties {Vp : PerfectCompleteValuation p O} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t)
    (eqv : PointSpace Λ K → Prop) (hv : VarietyProperties Λ) (hp : ValuativePointProperties Λ) (hm : ModelProperties Λ) (hN : NormalizedBlowupProperties Λ) :
    ExistsTubePointSameAdmissibleNormsOnBlowup (Vp := Vp) t F om eqv := by
  intro _hac V V' T I r₀ hW hTS hV'open hsnc P hP Q hPQ
  obtain ⟨⟨W0, hW0, hVW0⟩, -, hinv, -⟩ := hW
  obtain ⟨hW0var, -⟩ := hm.var hW0
  have hI : F.IsAdmissibleIdeal V I := ⟨hTS.1, hTS.2.1, hTS.2.2.1⟩
  have hVX : ∀ R1 ∈ V, ∃ R2 ∈ F.X, Dominates R1 R2 := by
    obtain ⟨J0, -, hJ0⟩ := hW0
    intro S hS
    have h := hVW0.1 hS
    rw [hJ0] at h
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.exists_dominates_of_mem_normalizedBlowup h
  have hne : V.Nonempty := by
    obtain ⟨R, hR, -⟩ := hP.1.2.2.1
    obtain ⟨R1, hR1, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.exists_dominates_of_mem_normalizedBlowup (hV'open.1 hR)
    exact ⟨R1, hR1⟩
  obtain ⟨hI'Q, hI'eq⟩ := hm.closeUp K j F W0 V I hW0 hVW0 hne hinv hI
  have hWmod : F.IsBlowupModel (normalizedBlowup W0 (extendByClosure V I)) := hm.isModel_blowup hW0 hI'Q
  obtain ⟨-, hresO⟩ := hN.res hW0var hI'Q.1 hVW0
  rw [hN.congr hI'eq] at hresO
  have hV'W' : V' ⊆ normalizedBlowup W0 (extendByClosure V I) := hV'open.1.trans hresO.1
  have hXdom : ∀ S ∈ V', ∃ R2 ∈ F.X, Dominates S R2 := by
    intro S hS
    obtain ⟨R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.exists_dominates_of_mem_normalizedBlowup (hV'open.1 hS)
    obtain ⟨R2, hR2, hd2⟩ := hVX R1 hR1
    exact ⟨R2, hR2, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.dominates_trans hd1 hd2⟩
  obtain ⟨R, hRV', cQ, h, hpts, hD⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.exists_shadow_mem_boundaryPoints_inUnitBall hv hp hm F hWmod hV'W' hXdom hsnc P hP Q hPQ
  obtain ⟨R1, hR1, hd1⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.exists_dominates_of_mem_normalizedBlowup (hV'open.1 hRV')
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.shadow Q h, hpts, hD, fun J hJ =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.PointShadow.untiltIdealNorm_shadow hp hW0var hVW0.1 (fun R0 hR0 => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LocalizedUntiltPoint.idealSheaf_subset_of_isOpenSubspace hVW0 hJ.1 hR0) h cQ hR1 hd1⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
