import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TiltPointOfRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt)

universe u

namespace ProductChartLift

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift.exists_tiltPoint_liesOver_boundaryTube_of_ringHom (Vp : PerfectCompleteValuation p O) {kb : Type u} [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedChartData A.F)
    (i : D.ι) (φ : D.A i →+* O) (hT0 : φ ⟨D.T, D.T_mem i⟩ ≠ 0) (hT1 : Vp.v (φ ⟨D.T, D.T_mem i⟩) < 1) :
    ∃ (ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb A.K) (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb A.K), ζ'.R = localizationAt (D.A i) (RingHom.ker φ) ∧
      (∀ (f : D.A i) (h : (f : A.K) ∈ ζ'.R), ζ'.η ⟨f, h⟩ = algebraMap O (FractionRing O) (φ f)) ∧
      LiesOverSeminormPoint ζ' w ∧
      w ∈ A.F.tube {R | R ∈ A.F.X ∧ (1 : A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R} ∧
      ∃ R₀ ∈ A.F.X, w.HasCenterOn R₀ ∧ D.A i ≤ R₀ ∧ (1 : A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R₀ := by
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨ζ', hR, hη⟩ := exists_tiltPoint_of_ringHom Vp (D.A i) φ
  have hAR : D.A i ≤ ζ'.R := fun x hx => hR ▸ le_localizationAt _ _ hx
  have hv : ∀ x : D.A i, ζ'.seminorm x = (Vp.v (φ x) : ℝ) := by
    intro x
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (hAR x.2), hη x (hAR x.2), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.norm_algebraMap]
  have hkb : ∀ c : kb, ζ'.seminorm (algebraMap kb A.K c) ≤ 1 := fun c =>
    (hv (algebraMap kb (D.A i) c)).trans_le (by exact_mod_cast Vp.le_one _)
  obtain ⟨w0, hw0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp ζ' hkb
  let w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb A.K :=
    ⟨w0.R, w0.v, w0.junk, w0.nonneg, w0.one, w0.mul, w0.add, w0.triv, w0.supp⟩
  have hwR : w.R = ζ'.R := hw0.1
  have hwv : ∀ f, w.v f = ζ'.seminorm f := hw0.2
  have hwA : ∀ x : D.A i, w.v x = (Vp.v (φ x) : ℝ) := fun x => (hwv _).trans (hv x)
  have hmem : ∀ x ∈ ζ'.R, x ∈ w.R := fun x hx => by rw [hwR]; exact hx
  have hTA : D.T ∈ D.A i := D.T_mem i
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hRs : ζ'.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (D.A i) := ⟨RingHom.ker φ, hP, hR⟩
  have hwX : w.R ∈ A.F.X := by rw [hwR]; exact (D.chart i).2 hRs
  have hTinv : D.T⁻¹ ∈ ζ'.R := by
    rw [hR]
    exact Algebra.subset_adjoin (Or.inr ⟨⟨D.T, hTA⟩, fun h => hT0 (RingHom.mem_ker.1 h), rfl⟩)
  have hw1 : (1 : A.K) ∈ A.F.π w.R := by
    rw [hwR]
    obtain ⟨S, -, -, -, hS⟩ := A.F.idl (D.A i) (D.chart i).1 (D.chart i).2
    have h1 := (D.π_eq _ ((D.chart i).2 hRs)).1
    rw [hS _ hRs] at h1 ⊢
    have h1' : D.T ^ D.r₀ ∈ Submodule.span ζ'.R S := h1
    have h2 := Submodule.smul_mem (Submodule.span ζ'.R S) (⟨D.T⁻¹ ^ D.r₀, pow_mem hTinv _⟩ : ζ'.R) h1'
    have h3 : (⟨D.T⁻¹ ^ D.r₀, pow_mem hTinv _⟩ : ζ'.R) • D.T ^ D.r₀ = 1 := by
      show D.T⁻¹ ^ D.r₀ * D.T ^ D.r₀ = 1
      rw [← mul_pow, inv_mul_cancel₀ D.T_ne, one_pow]
    rw [h3] at h2
    exact h2
  have := ltOneIdeal_isPrime Vp
  let P₀ : Ideal (D.A i) := (ltOneIdeal Vp).comap φ
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime φ (ltOneIdeal Vp)
  let R₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (D.A i) P₀
  have hR₀X : R₀ ∈ A.F.X := (D.chart i).2 ⟨P₀, hP₀, rfl⟩
  have hR₀le : R₀ ≤ ζ'.R := by
    rw [hR]
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => le_localizationAt _ _ hx) ?_)
    rintro x ⟨b, hb, rfl⟩
    refine Algebra.subset_adjoin (Or.inr ⟨b, fun h => hb ?_, rfl⟩)
    show Vp.v (φ b) < 1
    rw [RingHom.mem_ker.1 h, map_zero]; exact zero_lt_one
  have hvf : ∀ f ∈ R₀, ∃ a b : D.A i, b ∉ P₀ ∧ f = a / b ∧ w.v f = (Vp.v (φ a) : ℝ) := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP₀).1 hf
    refine ⟨a, b, hb, rfl, ?_⟩
    have hb1 : Vp.v (φ b) = 1 := (lt_or_eq_of_le (Vp.le_one _)).resolve_left hb
    have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hAR b.2))
    rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb), hwA, hwA, hb1, NNReal.coe_one, mul_one] at hm
    exact hm.symm
  have hle1 : ∀ f ∈ R₀, w.v f ≤ 1 := by
    intro f hf; obtain ⟨a, -, -, -, h⟩ := hvf f hf; rw [h]; exact_mod_cast Vp.le_one _
  have hcent : w.HasCenterOn R₀ := by
    refine ⟨fun x hx => hmem _ (hR₀le hx), fun f hf => ⟨hle1 f hf, ⟨fun hlt hU => ?_, fun hn => ?_⟩⟩⟩
    · obtain ⟨-, hne, hinv⟩ := hU
      have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hR₀le hinv))
      rw [mul_inv_cancel₀ hne, w.one] at hm
      have := mul_le_mul_of_nonneg_left (hle1 _ hinv) (w.nonneg f)
      rw [← hm, mul_one] at this
      linarith
    · by_contra hge
      obtain ⟨a, b, hb, rfl, h⟩ := hvf f hf
      rw [h] at hge
      have ha : a ∉ P₀ := fun ha => hge (by exact_mod_cast (show Vp.v (φ a) < 1 from ha))
      apply hn
      refine ⟨hf, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
      rw [inv_div]; exact (mem_localizationAt hP₀).2 ⟨b, a, ha, rfl⟩
  have hpull : (1 : A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R₀ := by
    intro h1
    have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R₀ ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R₀ {D.T ^ D.r₀} := by
      refine Submodule.span_le.2 ?_
      rintro f ⟨R, hRX, hdom, hf⟩
      have hf' : f ∈ Submodule.span R {D.T ^ D.r₀} := (D.π_eq R hRX).2 hf
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hf'
      exact Submodule.mem_span_singleton.2 ⟨⟨r, hdom.1 r.2⟩, hr⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hsub h1)
    have hr' : (r : A.K) * D.T ^ D.r₀ = 1 := hr
    have hTw : w.v (D.T ^ D.r₀) < 1 := by
      have h := hwA (⟨D.T, hTA⟩ ^ D.r₀)
      rw [map_pow, map_pow] at h
      rw [show D.T ^ D.r₀ = ((⟨D.T, hTA⟩ ^ D.r₀ : D.A i) : A.K) from rfl, h]
      exact_mod_cast pow_lt_one₀ (by positivity) hT1 (Nat.pos_iff_ne_zero.1 D.r₀_pos)
    have hm := w.mul _ (hmem _ (hR₀le r.2)) _ (hmem (D.T ^ D.r₀) (hAR (pow_mem hTA D.r₀)))
    rw [hr', w.one] at hm
    have := mul_le_mul_of_nonneg_right (hle1 _ r.2) (w.nonneg (D.T ^ D.r₀))
    rw [← hm, one_mul] at this
    linarith
  refine ⟨ζ', w, hR, hη, hw0, ⟨hwX, hw1, R₀, ⟨hR₀X, hpull⟩, hcent⟩, R₀, hR₀X, hcent,
    fun x hx => le_localizationAt _ _ hx, hpull⟩

end ProductChartLift

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
