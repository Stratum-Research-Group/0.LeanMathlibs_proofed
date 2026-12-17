import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ChartAgreement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PointRingHomLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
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

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift

universe u

namespace GeometricCenterFiber

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.pos_of_mem_spanIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {g g' : K} (hg : g ∈ R)
    (h : g' ∈ spanIn R {g}) (hpos : 0 < w.v g') : 0 < w.v g := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  have m := w.mul _ (hc.1 r.2) _ (hc.1 hg)
  rw [hr] at m
  rcases (w.nonneg g).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1, mul_zero] at m
    rw [m] at hpos
    exact absurd hpos (lt_irrefl 0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.not_isUnitIn_of_one_not_mem_spanIn {R : Subalgebra k K} {g : K} (h : (1 : K) ∉ spanIn R {g}) : ¬ IsUnitIn R g := by
  rintro ⟨-, hne, hinv⟩
  exact h (Submodule.mem_span_singleton.2 ⟨⟨_, hinv⟩, by
    rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hne⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.one_not_mem_spanIn_of_lt_one {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {g : K} (hg : g ∈ R)
    (hlt : w.v g < 1) : (1 : K) ∉ spanIn R {g} := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  have hne : g ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact zero_ne_one hr
  have e : g⁻¹ = r := (eq_inv_of_mul_eq_one_left hr).symm
  have hU : IsUnitIn R g := ⟨hg, hne, by rw [e]; exact r.2⟩
  rw [IdealNormDescentAlongLocalProduct.toFun_eq_one_of_isUnitIn hc hU] at hlt
  exact lt_irrefl _ hlt

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

section
variable {Λ kb K Kb : Type u} [CommRing Λ] [Field kb] {mt : ℕ} {t : Fin mt → Λ}
  [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.mem_spec_affineRing_of_isCenter (hPt : ValuativePointProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X)
    {D : DoubleChart p Λ K kb Kb} (hDX : spec D.R ⊆ X) {P : UntiltPoint Vp Λ K t} {j : D.S →+* WittVector p O}
    (hj : D.IsChartLift Vp P j) {R : Subalgebra Λ K} (hR : R ∈ X) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : R ∈ spec D.R := by
  obtain ⟨w, hw⟩ := untiltPointHasSeminorm Λ t K p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P
  have hwc : w.IsCentredAt R := (ExistsDescentOfBallConstTiltIdeal.isCenter_iff_center_of_liesOver hw R).1 hc
  obtain ⟨R', hR's, hc'⟩ := hPt.cen_ex (A := D.R) (w := w) (fun x hx => by rw [hw.1]; exact hj.1 ⟨x, hx⟩)
    (fun f hf => by rw [hw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift Vp D P j hj ⟨f, hf⟩)
  have e := hPt.cen_uniq hX hR (hDX hR's) hwc hc'
  rw [e]; exact hR's

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.isChartLift_of_sameGeometricCenter [IsLocalRing Λ] [CharP kb p] {red₀ : Λ →+* kb} {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis Vp Λ K kb Kb t jj) (hPt : ValuativePointProperties Λ) (hB : FrobeniusLiftBase Λ p kb red₀ s t φ)
    (hAC : MonicPolynomialsHaveRoots Vp) {D : DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {P₁ P₂ : UntiltPoint Vp Λ K t}
    {R : Subalgebra Λ K} (hR : R ∈ T.F.X) (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P₁ P₂ R) {j₁ : D.S →+* WittVector p O}
    (hj₁ : D.IsChartLift Vp P₁ j₁) {D₂ : DoubleChart p Λ K kb Kb} (hD₂ : D₂ ∈ T.ch)
    {j₂ : D₂.S →+* WittVector p O} (hj₂ : D₂.IsChartLift Vp P₂ j₂) :
    D.R ≤ R ∧ ∃ j, D.IsChartLift Vp P₂ j := by
  obtain ⟨-, hDX, hgen⟩ := T.chR D hD
  obtain ⟨-, hDX₂, hgen₂⟩ := T.chR D₂ hD₂
  have hMemSpecAffineRing := mem_spec_affineRing_of_isCenter hPt T.F.var hDX hj₁ hR hS.1
  have hRD₂ := mem_spec_affineRing_of_isCenter hPt T.F.var hDX₂ hj₂ hR hS.2.1
  have hDR := ExistsDescentOfBallConstTiltIdeal.le_of_mem_spec hMemSpecAffineRing
  refine ⟨hDR, ?_⟩
  obtain ⟨w₂, hw₂⟩ := untiltPointHasSeminorm Λ t K p O Vp (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) P₂
  have hc₂ : w₂.IsCentredAt R := (ExistsDescentOfBallConstTiltIdeal.isCenter_iff_center_of_liesOver hw₂ R).1 hS.2.1
  have hgR : ((D.πR : D.R) : K) ∈ R := hDR D.πR.2
  have hl₁ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D P₁ j₁ hj₁
  have hnu : ¬ IsUnitIn R ((D.πR : D.R) : K) := by
    have : P₁.seminorm ((D.πR : D.R) : K) < 1 := by rw [hl₁.1]; exact hl₁.2.2
    exact (hS.1.2 _ hgR).2.1 this
  have hspan : spanIn R {((D.πR : D.R) : K)} = spanIn R {((D₂.πR : D₂.R) : K)} := by
    rw [← hgen R hMemSpecAffineRing, hgen₂ R hRD₂]
  have hl₂ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift Vp D₂ P₂ j₂ hj₂
  have hpos : 0 < w₂.v ((D.πR : D.R) : K) :=
    pos_of_mem_spanIn hc₂ hgR (by rw [hspan]; exact Submodule.subset_span (Set.mem_singleton _))
      (by rw [hw₂.2, hl₂.1]; exact hl₂.2.1)
  have hsub : ∀ x : D.R, (x : K) ∈ P₂.R := fun x => hS.2.1.1 (hDR x.2)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase Vp Λ K kb Kb hB hAC T.red D P₂ (T.compat D hD) hsub
    (fun x => (hS.2.1.2 _ (hDR x.2)).1) (by rw [← hw₂.2]; exact hpos) ((hS.2.1.2 _ hgR).2.2 hnu)

end

section
variable {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.GeometricCenterFiber.exists_tiltChart_isChartForm (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) [FaithfulSMul kb yy.tiltData.Kb] (hPt : ValuativePointProperties kb)
    {D : DoubleChart p Λ yy.tiltData.Kh kb yy.tiltData.Kb} (hD : D ∈ yy.tiltData.T.ch) {τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb}
    {τc : D.S →+* O} (ht : D.IsChartForm Vp τP τc) :
    ∃ i, ∃ τc' : (yy.prod.tiltChart i).S →+* O, (yy.prod.tiltChart i).IsChartForm Vp τP τc' := by
  obtain ⟨wb, hwb⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp τP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm Vp D τP τc ht)
  have hle : ∀ x ∈ D.Rb, wb.v x ≤ 1 := fun x hx => by
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨x, hx⟩)
    rw [hwb.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm Vp D τP τc ht ⟨x, hx⟩ s hs]; exact_mod_cast Vp.le_one _
  have hDw : D.Rb ≤ wb.R := fun x hx => by rw [hwb.1]; exact ht.1 ⟨x, hx⟩
  obtain ⟨Rb₁, hRs, hc⟩ := hPt.cen_ex hDw hle
  obtain ⟨-, hDX, hgen⟩ := yy.tiltData.T.chRb D hD
  have hRX : Rb₁ ∈ yy.tiltData.T.Fb.X := hDX hRs
  have htp : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsTiltPoint Vp D.C τc := ht.2.1
  have hπv : wb.v ((D.πRb : D.Rb) : yy.tiltData.Kb) = Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τc) := by
    rw [hwb.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm Vp D τP τc ht]
  have hπlt : wb.v ((D.πRb : D.Rb) : yy.tiltData.Kb) < 1 := by rw [hπv]; exact_mod_cast htp.2
  have hπpos : 0 < wb.v ((D.πRb : D.Rb) : yy.tiltData.Kb) := by
    rw [hπv]; exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (Vp.eq_zero _ h0)))
  have hgR : ((D.πRb : D.Rb) : yy.tiltData.Kb) ∈ Rb₁ := ExistsDescentOfBallConstTiltIdeal.le_of_mem_spec hRs D.πRb.2
  have hZ : (1 : yy.tiltData.Kb) ∉ pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Rb₁ := by
    rw [hgen Rb₁ hRs]; exact one_not_mem_spanIn_of_lt_one hc hgR hπlt
  obtain ⟨i, hi⟩ := yy.prod.cover Rb₁ hRX hZ
  have hDC := yy.prod.tiltChart_mem i
  obtain ⟨-, -, hgen'⟩ := yy.tiltData.T.chRb _ hDC
  have hiR : (yy.prod.tiltChart i).Rb ≤ Rb₁ := ExistsDescentOfBallConstTiltIdeal.le_of_mem_spec hi
  have hgi : (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) ∈ Rb₁ := hiR (yy.prod.tiltChart i).πRb.2
  have hspan : spanIn Rb₁ {(((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb)} =
      spanIn Rb₁ {((D.πRb : D.Rb) : yy.tiltData.Kb)} := by
    rw [← hgen' Rb₁ hi, hgen Rb₁ hRs]
  have hilt : wb.v (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) < 1 :=
    (hc.2 _ hgi).2.2 (not_isUnitIn_of_one_not_mem_spanIn (by rw [hspan]; exact one_not_mem_spanIn_of_lt_one hc hgR hπlt))
  have hipos : 0 < wb.v (((yy.prod.tiltChart i).πRb : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) :=
    pos_of_mem_spanIn hc hgi (by rw [hspan]; exact Submodule.subset_span (Set.mem_singleton _)) hπpos
  refine ⟨i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint Vp Λ yy.tiltData.Kh kb yy.tiltData.Kb yy.tiltData.T.red (yy.prod.tiltChart i) τP (yy.tiltData.T.compat _ hDC)
    (fun x => by rw [← hwb.1]; exact hc.1 (hiR x.2)) (fun x => by rw [← hwb.2]; exact (hc.2 _ (hiR x.2)).1)
    (by rw [← hwb.2]; exact hipos) (by rw [← hwb.2]; exact hilt)⟩

end

end GeometricCenterFiber

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
