import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.UnitCoordinateShift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveReductionCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationRingUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedNilpotentUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ReductionBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace OpenMoveLocalizingPolynomial

theorem ne_zero_and_lt_one_and_dvd_pow_of_pow_eq (Vp : PerfectCompleteValuation p O) {t ϖ : O} {r₀ : ℕ} (h : Vp.v t ^ r₀ = Vp.v ϖ) (hr : 0 < r₀) (h0 : Vp.v ϖ ≠ 0)
    (h1 : Vp.v ϖ < 1) : t ≠ 0 ∧ Vp.v t < 1 ∧ ϖ ∣ t ^ r₀ := by
  refine ⟨fun ht => ?_, ?_, Vp.dvd_of_le _ _ (by rw [map_pow, h])⟩
  · rw [ht, map_zero, zero_pow (by omega)] at h; exact h0 h.symm
  · rcases (Vp.le_one t).lt_or_eq with hl | hl
    · exact hl
    · rw [hl, one_pow] at h; rw [← h] at h1; exact absurd h1 (lt_irrefl _)

theorem reflTransGen_or_of_reflTransGen_right {α : Type*} {r s : α → α → Prop} {a b : α} (h : Relation.ReflTransGen s a b) :
    Relation.ReflTransGen (fun x y => r x y ∨ s x y) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (Or.inr h)

end OpenMoveLocalizingPolynomial

set_option maxHeartbeats 1600000 in
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveLocalizingPolynomial in
theorem existsTorusMovesOfMoveRel (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] (hNV : ChartNormEqUntiltNormPow Vp Λ kb) (hNY : RadiusNormPowEqVarpiOfAdmissible Vp Λ kb) (hRU : ReductionUniqueOfSubsetCoords Vp) : ExistsTorusMovesOfMoveRel Vp Λ kb := by
  classical
  intro red mt tΛ KV _ _ j F V Tv r₀ om I hAC hCy hr hOC P P' hom
  obtain ⟨i, j', τ₀, ξ, ξe, ρ, β, ρB, Q, hL, hout, hue, hA, hR, hβ, hOm, ⟨jQ, τQ, hLQ, hAQ, hRQ⟩, ζQ, ζ', hIntQ,
    hXQ, hlQ, hl', htor⟩ := hOC P P' hom
  have hvar : Vp.v (admissibleMonomial (I.zc i).C ξ) = Vp.v (∏ l, τ₀ l ^ (I.zc i).C.α l) := ReductionBallValuation.v_admissibleMonomial_eq Vp hA
  have hϖv0 : Vp.v (admissibleMonomial (I.zc i).C ξ) ≠ 0 := by
    rw [hvar]; exact fun h => hL.2.1.2.1 (Vp.eq_zero _ h)
  have hϖ0 : admissibleMonomial (I.zc i).C ξ ≠ 0 := fun h => hϖv0 (by rw [h, map_zero])
  have hϖ1 : Vp.v (admissibleMonomial (I.zc i).C ξ) < 1 := by rw [hvar]; exact hL.2.1.2.2
  have hr0 : 0 < r₀ := by omega
  obtain ⟨tQ, htQ⟩ := hIntQ ⟨I.D.T, I.D.T_mem i⟩
  have hNQ := hNY red _ F V Tv r₀ om I i ζQ ξ ξe tQ Q jQ τQ hLQ hAQ hXQ hout hue htQ
  obtain ⟨htQ0, htQ1, htQd⟩ := ne_zero_and_lt_one_and_dvd_pow_of_pow_eq Vp hNQ hr0 hϖv0 hϖ1
  have hTQ : ∀ t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 I.D.T t → t ≠ 0 ∧ Vp.v t < 1 := fun t ht => by
    rw [hasValue_unique ht htQ]; exact ⟨htQ0, htQ1⟩
  obtain ⟨q, hq⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.existsMixedPresentation kb I.A.K (I.D.CB i) I.D.T (I.D.sep i).2 (by rw [(I.D.X_eq i).2]; exact I.D.T_X)
  have hcoef := I.coefB i q hq
  let bc : Fin (I.nB i) → Fin (I.D.CB i).e := fun c =>
    Fin.cast ((I.D.dimN i).2.2.2).symm (Fin.cast ((I.D.dimN i).2.2.1) (I.bix i c))
  have hbc : Function.Injective bc := by
    intro c c' h
    have h2 : ((I.bix i c : Fin (I.D.CA i).e) : ℕ) = I.bix i c' := by simpa [bc, Fin.ext_iff] using h
    exact (I.bix i).injective (Fin.ext h2)
  have hbω : ∀ c, ((I.bY i c : I.D.A i) : I.A.K) = (I.D.CB i).ω (bc c) := by
    intro c
    rw [I.b_ω, I.prod.ω_eq]
    congr 1
  let a' : Fin (I.D.CB i).e → O := Function.extend bc β 0
  have ha'c : ∀ c, a' (bc c) = β c := fun c => hbc.extend_apply β 0 c
  have ha' : ∀ b, Vp.v (a' b) < 1 := by
    intro b
    by_cases h : ∃ c, bc c = b
    · obtain ⟨c, rfl⟩ := h; rw [ha'c]; exact hβ c
    · show Vp.v (Function.extend bc β 0 b) < 1
      rw [Function.extend_apply' _ _ _ h]; simp
  have hIntQ' : ∀ x ∈ I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 x c := fun x hx => hIntQ ⟨x, hx⟩
  obtain ⟨ζ0, hmv0, hInt0, hX0, hθ0, hω0, hT0⟩ := exists_isOpenMove_add_unitCoord I.A I.D i q hq hcoef ζQ hIntQ' hTQ a' ha'
  have hX0' : ∀ a, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 (I.D.X a) (Sum.elim (fun l => ξ l.1) ξe (I.lab i a)) := by
    intro a
    have h := hX0 a _ (by rw [(I.D.X_eq i).2]; exact I.Xmem i a) (by rw [(I.D.X_eq i).2]; exact hXQ a)
    rwa [(I.D.X_eq i).2] at h
  have ht0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 I.D.T tQ := hT0 tQ htQ
  have hInt0' : ∀ a : I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 a c := fun a => hInt0 a a.2
  have hpi : ∀ (ζ : TubeTiltPoint Vp I.A) (h : ∀ a : I.D.A i, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 a c), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 I.D.T tQ →
      admissibleMonomial (I.zc i).C ξ ∣ valueRingHom ζ.1 (I.D.A i) h (uniformizerOnChart I.D i) := by
    intro ζ h ht
    have hv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ.1 ((uniformizerOnChart I.D i : I.D.A i) : I.A.K) (tQ ^ r₀) := by
      have : ((uniformizerOnChart I.D i : I.D.A i) : I.A.K) = I.D.T ^ r₀ := by
        simp only [uniformizerOnChart, SubmonoidClass.coe_pow, I.r₀_eq]
      rw [this]; exact hasValue_pow ht r₀
    rw [valueRingHom_eq_of_hasValue ζ.1 _ h (uniformizerOnChart I.D i) hv]
    exact htQd
  obtain ⟨evQ, eQ⟩ : ∃ ev : I.D.A i ⧸ Ideal.span {uniformizerOnChart I.D i} →+* O ⧸ Ideal.span {admissibleMonomial (I.zc i).C ξ},
      ∀ (a : I.D.A i) (c : O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 a c → ev (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ c :=
    ⟨_, fun a c hc => quotientValueRingHom_mk ζQ.1 (I.D.A i) hIntQ (uniformizerOnChart I.D i) _ (hpi ζQ hIntQ htQ) a hc⟩
  obtain ⟨ev0, e0⟩ : ∃ ev : I.D.A i ⧸ Ideal.span {uniformizerOnChart I.D i} →+* O ⧸ Ideal.span {admissibleMonomial (I.zc i).C ξ},
      ∀ (a : I.D.A i) (c : O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 a c → ev (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ c :=
    ⟨_, fun a c hc => quotientValueRingHom_mk ζ0.1 (I.D.A i) hInt0' (uniformizerOnChart I.D i) _ (hpi ζ0 hInt0' ht0) a hc⟩
  obtain ⟨jQ2, τQ2, ξ2, ξe2, ρ2, hL2, hout2, hue2, hA2, hX2, hR2, hρ2⟩ := (I.RD i ζQ Q hIntQ).mp hlQ
  have hξ : ξ = ξ2 := by
    funext l
    by_cases hl : l ∈ I.J i
    · have h1 := hXQ ((I.lab i).symm (Sum.inl ⟨l, hl⟩))
      have h2 := hX2 ((I.lab i).symm (Sum.inl ⟨l, hl⟩))
      simp only [Equiv.apply_symm_apply, Sum.elim_inl] at h1 h2
      exact hasValue_unique h1 h2
    · rw [hout l hl, hout2 l hl]
  have hξe : ξe = ξe2 := by
    funext e
    have h1 := hXQ ((I.lab i).symm (Sum.inr e))
    have h2 := hX2 ((I.lab i).symm (Sum.inr e))
    simp only [Equiv.apply_symm_apply, Sum.elim_inr] at h1 h2
    exact hasValue_unique h1 h2
  subst hξ hξe
  have hρQ : ρB.comp (I.τ i).tau = ρ2 :=
    hRU (I.zc i) Q.1 (I.J i) (I.r' i) jQ jQ2 τQ τQ2 ξ ξe (ρB.comp (I.τ i).tau) ρ2 (I.hJ i)
      hAC hCy hLQ hL2 hAQ hRQ hR2
  have hsQ : evQ.comp (I.sπ i) = ρB.comp (I.τ i).tau := by
    rw [hρQ]
    refine RingHom.ext fun e => ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I.sπ i e)
    obtain ⟨c, hc⟩ := hIntQ a
    rw [RingHom.comp_apply, ← ha, eQ a c hc, hρ2 e a c ha hc]
  obtain ⟨r1, hr1, hclose⟩ := exists_lt_one_v_sub_le_of_isOpenMove (I.D.A i) q hcoef ζQ.1 ζ0.1 hmv0 hIntQ'
  have htt : ev0.comp (I.tπ i) = evQ.comp (I.tπ i) := by
    refine ringHom_eq_of_formallyUnramified_torsorAlgebra Vp kb (I.zc i).S (I.zc i).C (I.J i) (I.lab i) _ _ _ (I.unr i) hϖ0 ?_ ?_ ?_
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, I.tX, e0 ⟨_, I.Xmem i a⟩ _ (hX0' a), eQ ⟨_, I.Xmem i a⟩ _ (hXQ a)]
    · intro l
      obtain ⟨c, hc⟩ := hIntQ ⟨_, I.θBmem i (I.σB i l)⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, I.tθ, eQ _ c hc, e0 _ c (hθ0 _ c (I.θBmem i _) hc)]
    · refine ReductionBallValuation.exists_mem_span_of_forall_v_le_lt_one Vp _ r1 hr1 fun e => ?_
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I.tπ i e)
      obtain ⟨c, hc⟩ := hIntQ a
      obtain ⟨c', hc'⟩ := hInt0' a
      refine ⟨c' - c, ?_, hclose a a.2 c c' hc hc'⟩
      rw [RingHom.comp_apply, RingHom.comp_apply, ← ha, e0 a c' hc', eQ a c hc, map_sub]
  obtain ⟨ev, hev1, hev2, hev3⟩ := I.t_eq i
  obtain ⟨ev', hev'1, hev'2⟩ := I.inv i
  have hinv : ev'.comp (I.τ i).tau = I.sπ i :=
    comp_map_eq_of_neg_fiberCoord (I.τ i) (I.t0 i) (I.add i) (I.sπ i) (I.tπ i) (fun c => Ideal.Quotient.mk _ (I.bY i c)) ev ev'
      hev1 hev2 hev3 hev'1 hev'2
  have hb0 : ∀ c, ev0 (Ideal.Quotient.mk _ (I.bY i c)) =
      evQ (Ideal.Quotient.mk _ (I.bY i c)) + Ideal.Quotient.mk _ (β c) := by
    intro c
    obtain ⟨cb, hcb⟩ := hIntQ (I.bY i c)
    have hmem : (I.D.CB i).ω (bc c) ∈ I.D.A i := by rw [← hbω c]; exact (I.bY i c).2
    have hcb' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζQ.1 ((I.D.CB i).ω (bc c)) cb := by rw [← hbω c]; exact hcb
    have h0 := hω0 (bc c) cb hmem hcb'
    rw [ha'c, ← hbω c] at h0
    rw [eQ _ cb hcb, e0 _ (cb + β c) h0, map_add]
  have hnil : ∀ c, IsNilpotent (Ideal.Quotient.mk (Ideal.span {admissibleMonomial (I.zc i).C ξ}) (β c)) :=
    fun c => isNilpotent_of_valuation_lt Vp _ _ hϖ0 (hβ c)
  have h1 : (evQ.comp ev).comp (I.τ i).baseMap = ρB.comp (I.τ i).tau := by
    rw [RingHom.comp_assoc, hev1, hsQ]
  have h1b : ∀ c, (evQ.comp ev) ((I.τ i).fiberCoord c) = evQ (Ideal.Quotient.mk _ (I.bY i c)) := fun c => by
    rw [RingHom.comp_apply, hev2]
  have h3 : (ev0.comp ev').comp (I.τ i).baseMap = (evQ.comp ev).comp (I.τ i).tau := by
    calc (ev0.comp ev').comp (I.τ i).baseMap = ev0.comp (I.tπ i) := by rw [RingHom.comp_assoc, hev'1]
      _ = evQ.comp (I.tπ i) := htt
      _ = evQ.comp (ev.comp (I.τ i).tau) := by rw [← hev3]
      _ = (evQ.comp ev).comp (I.τ i).tau := (RingHom.comp_assoc _ _ _).symm
  have h3b : ∀ c, (ev0.comp ev') ((I.τ i).fiberCoord c) =
      -(evQ (Ideal.Quotient.mk _ (I.bY i c)) + Ideal.Quotient.mk _ (β c)) := fun c => by
    rw [RingHom.comp_apply, hev'2, ev0.map_neg, hb0]
  have hs0' : (ev0.comp ev').comp (I.τ i).tau = ρ :=
    comp_map_eq_of_isPointOfBasicOpen_of_isNilpotent (I.τ i) (I.t0 i) (I.add i) ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB hOm hnil
      (fun c => evQ (Ideal.Quotient.mk _ (I.bY i c))) (evQ.comp ev) (ev0.comp ev') h1 h1b h3 h3b
  have hs0 : ev0.comp (I.sπ i) = ρ := by rw [← hinv, ← RingHom.comp_assoc, hs0']
  have hlies0 : I.LiesOver ζ0 P := by
    refine (I.RD i ζ0 P hInt0').mpr ⟨j', τ₀, ξ, ξe, ρ, hL, hout, hue, hA, hX0', hR, fun e a c ha hc => ?_⟩
    rw [← hs0, RingHom.comp_apply, ← ha, e0 a c hc]
  have hT0' : ∀ t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ0.1 I.D.T t → t ≠ 0 ∧ Vp.v t < 1 := fun t ht => by
    rw [hasValue_unique ht ht0]; exact ⟨htQ0, htQ1⟩
  have hmvQ := isOpenMove_reverse_of_unitCoord_shift I.A I.D i q hq hcoef ζQ ζ0 hIntQ' hInt0 hT0' hmv0 a' ha' hX0 hθ0 hω0
  have htor' : Relation.ReflTransGen (fun y y' => I.OpenMove y y' ∨ I.TorusMove y y') ζQ ζ' := reflTransGen_or_of_reflTransGen_right htor
  exact ⟨ζ0, ζ', hlies0, hl', Relation.ReflTransGen.head (Or.inl ⟨i, q, Or.inr hq, hmvQ⟩) htor'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
