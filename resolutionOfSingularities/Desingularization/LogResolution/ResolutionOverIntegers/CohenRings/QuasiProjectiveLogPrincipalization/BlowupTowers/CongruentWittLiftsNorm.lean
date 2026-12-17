import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CongruentWittLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UnitPartCongruence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift (wittImage untiltFieldNorm_wittImage untiltFieldNorm_wittImage_le_one seminorm_eq_untiltFieldNorm_eval untiltFieldNorm_eval_eq_one_of_isUnitIn untiltFieldNorm_eval_le_one_of_isCenter)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.CommonWittLift.CongruentWittLifts (HasCongruentWittLifts hasCongruentWittLifts_add hasCongruentWittLifts_mul hasCongruentWittLifts_inv centerRingHom algebraMap_centerRingHom_eq_eval untiltRingNorm_centerRingHom_le_of_mem_span constantCoeff_sub_mem_span_of_mk_eq mk_eq_of_wittImage_eq)
universe u

namespace CommonApproximation
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
variable {Λ K' : Type u} [CommRing Λ] [Field K'] [Algebra Λ K'] {mΛ : ℕ} {tΛ : Fin mΛ → Λ}

theorem constantCoeff_sub_mem_span_of_untiltNorm_le {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ϖ : O} (hp : untiltNorm V ξ (p : WittVector p O) ≤ V.v ϖ)
    {a b : WittVector p O} (h : untiltNorm V ξ (a - b) ≤ V.v ϖ) :
    WittVector.constantCoeff a - WittVector.constantCoeff b ∈ Ideal.span {ϖ} := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnitPartReading.constantCoeff_mem_span_of_mem_span_teichmuller V hξ ϖ hp (a - b)
    (((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.1 _ ϖ).1 h)
  rwa [map_sub] at this

theorem hasCongruentWittLifts_of_untiltNorm_sub_le {ϖ : O} {P' Q' : UntiltPoint V Λ K' tΛ} {f : K'} (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R)
    (wP wQ : WittVector p O) (eP : untiltMap V P'.ξ wP = P'.η ⟨f, h1⟩) (eQ : untiltMap V Q'.ξ wQ = Q'.η ⟨f, h2⟩)
    (hp : untiltNorm V Q'.ξ (p : WittVector p O) ≤ V.v ϖ) (h : untiltNorm V Q'.ξ (wQ - wP) ≤ V.v ϖ) : HasCongruentWittLifts ϖ P' Q' f := by
  refine ⟨h1, h2, wP, wQ, eP, eQ, ?_⟩
  rw [← neg_sub]
  exact (Ideal.neg_mem_iff _).2 (constantCoeff_sub_mem_span_of_untiltNorm_le Q'.dist hp h)

theorem valuation_eq_one_of_sub_mem_span {ϖ : O} (hϖ : V.v ϖ < 1) {a b : O} (h : a - b ∈ Ideal.span {ϖ}) (ha : V.v a = 1) :
    V.v b = 1 := by
  by_contra hb
  have hb' : V.v b < 1 := lt_of_le_of_ne (V.le_one b) hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have hd : V.v (a - b) < 1 := by
    rw [← hc, map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hϖ
  have : V.v a < 1 := by
    have e : a = (a - b) + b := by ring
    rw [e]; exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt hd hb')
  rw [ha] at this; exact lt_irrefl _ this

theorem valuation_lt_one_iff_of_sub_mem_span {ϖ : O} (hϖ : V.v ϖ < 1) {a b : O} (h : a - b ∈ Ideal.span {ϖ}) :
    V.v a < 1 ↔ V.v b < 1 := by
  have h' : b - a ∈ Ideal.span {ϖ} := by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 h
  constructor
  · intro ha; by_contra hb
    have := valuation_eq_one_of_sub_mem_span hϖ h' (le_antisymm (V.le_one b) (not_lt.1 hb))
    rw [this] at ha; exact lt_irrefl _ ha
  · intro hb; by_contra ha
    have := valuation_eq_one_of_sub_mem_span hϖ h (le_antisymm (V.le_one a) (not_lt.1 ha))
    rw [this] at hb; exact lt_irrefl _ hb

theorem untiltFieldNorm_eval_lt_one_iff_of_hasCongruentWittLifts {ϖ : O} (hϖ : V.v ϖ < 1) {P' Q' : UntiltPoint V Λ K' tΛ} {f : K'} (h : HasCongruentWittLifts ϖ P' Q' f)
    (h1 : f ∈ P'.R) (h2 : f ∈ Q'.R) :
    untiltFieldNorm V P'.ξ (P'.η ⟨f, h1⟩) < 1 ↔ untiltFieldNorm V Q'.ξ (Q'.η ⟨f, h2⟩) < 1 := by
  obtain ⟨h1', h2', wP, wQ, eP, eQ, hw⟩ := h
  have eP' : P'.η ⟨f, h1⟩ = wittImage V P'.ξ wP := eP.symm
  have eQ' : Q'.η ⟨f, h2⟩ = wittImage V Q'.ξ wQ := eQ.symm
  rw [eP', eQ', untiltFieldNorm_wittImage P'.dist, untiltFieldNorm_wittImage Q'.dist, untiltNorm_lt_one_iff P'.dist, untiltNorm_lt_one_iff Q'.dist]
  exact valuation_lt_one_iff_of_sub_mem_span hϖ hw

theorem untiltFieldNorm_eval_le_one_of_hasCongruentWittLifts {ϖ : O} {P' Q' : UntiltPoint V Λ K' tΛ} {f : K'} (h : HasCongruentWittLifts ϖ P' Q' f) (h2 : f ∈ Q'.R) :
    untiltFieldNorm V Q'.ξ (Q'.η ⟨f, h2⟩) ≤ 1 := by
  obtain ⟨-, h2', -, wQ, -, eQ, -⟩ := h
  have eQ' : Q'.η ⟨f, h2⟩ = wittImage V Q'.ξ wQ := eQ.symm
  rw [eQ']; exact untiltFieldNorm_wittImage_le_one Q'.dist wQ

theorem isCenter_of_hasCongruentWittLifts {ϖ : O} (hϖ : V.v ϖ < 1) {P' Q' : UntiltPoint V Λ K' tΛ} {R' : Subalgebra Λ K'}
    (hc : IsCenter P' R') (hN : ∀ f ∈ R', HasCongruentWittLifts ϖ P' Q' f) : IsCenter Q' R' := by
  refine ⟨fun f hf => (hN f hf).2.1, fun f hf => ?_⟩
  have h1 : f ∈ P'.R := hc.1 hf
  have h2 : f ∈ Q'.R := (hN f hf).2.1
  refine ⟨by rw [seminorm_eq_untiltFieldNorm_eval Q' h2]; exact_mod_cast untiltFieldNorm_eval_le_one_of_hasCongruentWittLifts (hN f hf) h2, ?_⟩
  rw [← (hc.2 f hf).2, seminorm_eq_untiltFieldNorm_eval Q' h2, seminorm_eq_untiltFieldNorm_eval P' h1]
  norm_cast
  exact (untiltFieldNorm_eval_lt_one_iff_of_hasCongruentWittLifts hϖ (hN f hf) h1 h2).symm

theorem exists_inv_mem_support_of_hasCongruentWittLifts {ϖ : O} (hϖ : V.v ϖ < 1) {P' Q' : UntiltPoint V Λ K' tΛ} {f : K'} (h : HasCongruentWittLifts ϖ P' Q' f)
    (h1 : f ∈ P'.R) (hP1 : untiltFieldNorm V P'.ξ (P'.η ⟨f, h1⟩) = 1) :
    ∃ i2 : f⁻¹ ∈ Q'.R, untiltFieldNorm V Q'.ξ (Q'.η ⟨f⁻¹, i2⟩) ≤ 1 := by
  have h2 : f ∈ Q'.R := h.2.1
  have hQ1 : untiltFieldNorm V Q'.ξ (Q'.η ⟨f, h2⟩) = 1 := by
    refine le_antisymm (untiltFieldNorm_eval_le_one_of_hasCongruentWittLifts h h2) (not_lt.1 fun hlt => ?_)
    have := (untiltFieldNorm_eval_lt_one_iff_of_hasCongruentWittLifts hϖ h h1 h2).2 hlt
    rw [hP1] at this; exact lt_irrefl _ this
  have hCy := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V Q'.ξ Q'.dist
  have hne : Q'.η ⟨f, h2⟩ ≠ 0 := fun h0 => by rw [h0, (hCy.2.2.2.2.1 0).2 rfl] at hQ1; exact zero_ne_one hQ1
  have hU : IsUnitIn Q'.R f := by
    by_contra hn; exact hne ((Q'.ker ⟨f, h2⟩).2 hn)
  have hf0 : f ≠ 0 := hU.2.1
  refine ⟨hU.2.2, ?_⟩
  have e : (⟨f, h2⟩ * ⟨f⁻¹, hU.2.2⟩ : Q'.R) = 1 := Subtype.ext (mul_inv_cancel₀ hf0)
  have hm := congrArg (untiltFieldNorm V Q'.ξ) (congrArg Q'.η e)
  rw [map_mul, map_one, hCy.2.2.1, hQ1, one_mul] at hm
  have h1' : untiltFieldNorm V Q'.ξ (1 : UntiltField V Q'.ξ) = 1 := untiltFieldNorm_one Q'.dist
  rw [hm, h1']

theorem untiltNorm_sub_le_of_congr_teichmuller {n : ℕ} {S : Type u} [CommRing S] {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} {j j' : S →+* WittVector p O}
    (hd : IsDistinguished V (j' (C.definingEquation p))) {ϖ0 : O}
    (h : ∀ s, ((Ideal.Quotient.mk _).comp j') s - Ideal.Quotient.mk (Ideal.span {j' (C.definingEquation p)}) (j s) ∈
      Ideal.span {Ideal.Quotient.mk (Ideal.span {j' (C.definingEquation p)}) (WittVector.teichmuller p ϖ0)}) (s : S) :
    untiltNorm V (j' (C.definingEquation p)) (j' s - j s) ≤ V.v ϖ0 := by
  obtain ⟨c0, hc0⟩ := Ideal.mem_span_singleton'.1 (h s)
  obtain ⟨c1, rfl⟩ := Ideal.Quotient.mk_surjective c0
  rw [RingHom.comp_apply, ← map_mul, ← map_sub, Ideal.Quotient.eq] at hc0
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hc0
  refine ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd).2.2.2.1 _ ϖ0).2 (Ideal.mem_span_pair.2 ⟨c1, -b, ?_⟩)
  linear_combination (-1 : WittVector p O) * hb

theorem hasCongruentWittLifts_of_mem_localizationAt {ϖ : O} (hϖ : V.v ϖ < 1) {P' Q' : UntiltPoint V Λ K' tΛ} {A : Subalgebra Λ K'} {q : Ideal A}
    (hc : IsCenter P' (localizationAt A q))
    (hP0 : WittVector.constantCoeff P'.ξ ∈ Ideal.span {ϖ}) (hQ0 : WittVector.constantCoeff Q'.ξ ∈ Ideal.span {ϖ})
    (hA : ∀ a ∈ A, HasCongruentWittLifts ϖ P' Q' a) : ∀ f ∈ localizationAt A q, HasCongruentWittLifts ϖ P' Q' f := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hA x hx
    · have hbA : ((b : A) : K') ∈ localizationAt A q := Algebra.subset_adjoin (Or.inl b.2)
      have hbi : ((b : A) : K')⁻¹ ∈ localizationAt A q := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      have hb0 : ((b : A) : K') ≠ 0 := fun h0 => hb (by
        have : b = 0 := Subtype.ext h0
        rw [this]; exact q.zero_mem)
      have hU : IsUnitIn (localizationAt A q) (b : K') := ⟨hbA, hb0, hbi⟩
      have hN := hA _ b.2
      have h1 : ((b : A) : K') ∈ P'.R := hc.1 hbA
      have i1 : ((b : A) : K')⁻¹ ∈ P'.R := hc.1 hbi
      have n1 : untiltFieldNorm V P'.ξ (P'.η ⟨_, i1⟩) ≤ 1 := untiltFieldNorm_eval_le_one_of_isCenter hc hbi i1
      obtain ⟨i2, n2⟩ := exists_inv_mem_support_of_hasCongruentWittLifts hϖ hN h1 (untiltFieldNorm_eval_eq_one_of_isUnitIn hc hU h1)
      exact hasCongruentWittLifts_inv hP0 hQ0 hN hb0 i1 i2 n1 n2
  | algebraMap r => exact hA _ (A.algebraMap_mem r)
  | add x y _ _ hx hy => exact hasCongruentWittLifts_add hx hy
  | mul x y _ _ hx hy => exact hasCongruentWittLifts_mul hx hy

theorem nearAt_of_hasCongruentWittLifts {ϖ : O} (hϖ : V.v ϖ < 1) {P' Q' : UntiltPoint V Λ K' tΛ} {R' : Subalgebra Λ K'}
    (hcP : IsCenter P' R') (hcQ : IsCenter Q' R')
    (hP0 : WittVector.constantCoeff P'.ξ ∈ Ideal.span {ϖ}) (hQ0 : WittVector.constantCoeff Q'.ξ ∈ Ideal.span {ϖ})
    (hN : ∀ f ∈ R', HasCongruentWittLifts ϖ P' Q' f) {π : IdealSheaf Λ K'} {S : Set K'} (hπ : π R' = spanIn R' S)
    (hNormLeVarpiP : ∀ s ∈ S, ∃ h : s ∈ P'.R, untiltFieldNorm V P'.ξ (P'.η ⟨s, h⟩) ≤ V.v ϖ)
    (hNormLeVarpiQ : ∀ s ∈ S, ∃ h : s ∈ Q'.R, untiltFieldNorm V Q'.ξ (Q'.η ⟨s, h⟩) ≤ V.v ϖ) :
    NearAt π R' P' Q' := by
  refine ⟨centerRingHom P' hcP, centerRingHom Q' hcQ, fun x h => algebraMap_centerRingHom_eq_eval P' hcP x h, fun x h => algebraMap_centerRingHom_eq_eval Q' hcQ x h, ϖ, hϖ,
    untiltRingNorm_centerRingHom_le_of_mem_span hcP hNormLeVarpiP hπ, untiltRingNorm_centerRingHom_le_of_mem_span hcQ hNormLeVarpiQ hπ, fun a wP wQ eP eQ => ?_⟩
  obtain ⟨h1, h2, vP, vQ, fP, fQ, hv⟩ := hN a a.2
  have mP : Ideal.Quotient.mk (Ideal.span {P'.ξ}) wP = Ideal.Quotient.mk _ vP := by
    apply mk_eq_of_wittImage_eq P'.dist
    show algebraMap _ (UntiltField V P'.ξ) (Ideal.Quotient.mk _ wP) = _
    rw [eP, algebraMap_centerRingHom_eq_eval P' hcP a h1]; exact fP.symm
  have mQ : Ideal.Quotient.mk (Ideal.span {Q'.ξ}) wQ = Ideal.Quotient.mk _ vQ := by
    apply mk_eq_of_wittImage_eq Q'.dist
    show algebraMap _ (UntiltField V Q'.ξ) (Ideal.Quotient.mk _ wQ) = _
    rw [eQ, algebraMap_centerRingHom_eq_eval Q' hcQ a h2]; exact fQ.symm
  have cP := constantCoeff_sub_mem_span_of_mk_eq hP0 mP
  have cQ := constantCoeff_sub_mem_span_of_mk_eq hQ0 mQ
  have e : WittVector.constantCoeff wP - WittVector.constantCoeff wQ =
      (WittVector.constantCoeff wP - WittVector.constantCoeff vP) +
        (WittVector.constantCoeff vP - WittVector.constantCoeff vQ) -
        (WittVector.constantCoeff wQ - WittVector.constantCoeff vQ) := by ring
  rw [e]; exact sub_mem (add_mem cP hv) cQ
end
end CommonApproximation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
