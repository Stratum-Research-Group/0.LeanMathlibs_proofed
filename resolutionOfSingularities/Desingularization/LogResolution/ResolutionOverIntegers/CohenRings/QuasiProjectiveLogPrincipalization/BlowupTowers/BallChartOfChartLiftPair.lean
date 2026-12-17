import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RelativeCloseness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LaurentMonomialCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.DefiningEquationSpan
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltPointSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
universe u

namespace RelativeCloseness
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}

theorem chartDistance_le_of_laurentCoords {n n'' : ℕ} {S S'' : Type u} [CommRing S] [CommRing S''] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (C'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n'' S'') {j j' : S →+* WittVector p O} {j'' j''' : S'' →+* WittVector p O} {τ : Fin n → O}
    {cc : WittVector p O} (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (h1 : Ideal.span {j' (C.definingEquation p)} = Ideal.span {ξ}) (h2 : Ideal.span {j''' (C''.definingEquation p)} = Ideal.span {ξ})
    (hd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' < 1) (hrel : CoordsAreLaurentMonomials C C'' j j' j'' j''' cc) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C'' j'' j''' ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' := by
  set d := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V C j j' with hddef
  have cg1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq V h1
  have cg2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_congr_of_span_eq V h2
  have term : ∀ i, untiltNorm V ξ (j' (C.coord i) - j (C.coord i)) / untiltNorm V ξ (j (C.logFactor i)) ≤ d := by
    intro i
    have := Finset.le_sup (f := fun i => untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) /
      untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i))) (Finset.mem_univ i)
    rw [cg1, cg1] at this; exact this
  have hposx : ∀ i ∈ C.xs, 0 < untiltNorm V ξ (j (C.coord i)) := fun i hi => by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord V hj hξ i hi]
    exact pos_iff_ne_zero.2 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.v_ne_zero_of_isLift V hj i hi)
  have hcl : ∀ i ∈ C.xs, IsRelativelyClose V ξ d (j (C.coord i)) (j' (C.coord i)) := fun i hi => by
    have t := term i
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor at t; rw [if_pos hi] at t
    unfold IsRelativelyClose
    exact (div_le_iff₀ (hposx i hi)).1 t
  have h1one : untiltNorm V ξ 1 = 1 := (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  refine Finset.sup_le (fun l _ => ?_)
  show untiltNorm V (j''' (C''.definingEquation p)) (j''' (C''.coord l) - j'' (C''.coord l)) / untiltNorm V (j''' (C''.definingEquation p)) (j'' (C''.logFactor l)) ≤ d
  rw [cg2, cg2]
  rcases hrel l with ⟨a, b, ha, e1, e2⟩ | ⟨hl, m, hm, e1, e2⟩
  · have hc : IsRelativelyClose V ξ d (j'' (C''.coord l)) (j''' (C''.coord l)) :=
      close_of_laurentMonomial_eq hξ hd (fun i => j (C.coord i)) (fun i => j' (C.coord i)) cc a b
        (fun i hai => hcl i (by by_contra hn; exact hai (ha i hn)))
        (fun i hai => hposx i (by by_contra hn; exact hai (ha i hn))) e1 e2
    unfold IsRelativelyClose at hc
    by_cases hl : l ∈ C''.xs
    · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor; rw [if_pos hl]
      rcases eq_zero_or_pos (untiltNorm V ξ (j'' (C''.coord l))) with h0 | hp
      · rw [h0, div_zero]; positivity
      · exact (div_le_iff₀ hp).2 hc
    · unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor; rw [if_neg hl, map_one, h1one, div_one]
      calc untiltNorm V ξ (j''' (C''.coord l) - j'' (C''.coord l)) ≤ d * untiltNorm V ξ (j'' (C''.coord l)) := hc
        _ ≤ d * 1 := by gcongr; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_le_one V ξ _
        _ = d := mul_one d
  · have t := term m
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor at t ⊢; rw [if_neg hm, map_one] at t; rw [if_neg hl, e1, e2, map_one]; exact t
end
end RelativeCloseness

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem radiusTorsorBallChart_of_chartLiftPair (h : RadiusTorsorChartWithLifts Λ p κ red s t φ) : LiftedPointInBallOnTorsorBlowup Λ p κ red s t φ := by
  intro K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hprem hAC V T r₀ mm P P' hV hpr hr0 htors hmI hmInv hmono
    hsnc hP hres hP' hT r Q Q' c hr hr1 hQ hres' hsup hcP hcQ
  obtain ⟨cV, jP, jQ, τP, τQ, hlP, hlQ, hsc, hd⟩ := hQ
  have hd' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp cV.C jP jQ < r.toNNReal := by simpa using hd
  have hd1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp cV.C jP jQ < 1 := lt_of_lt_of_le hd' (Real.toNNReal_le_one.2 hr1)
  obtain ⟨c'', j'', j''', τ'', τ''', hl'', hl''', hsc'', hrel⟩ := h K K₂ j F F₂ O Vp hprem hAC V T r₀ mm P P' hV hpr
    hr0 htors hmI hmInv hmono hsnc hP hres hP' hT Q Q' c hres' hsup hcP hcQ cV jP jQ τP τQ hlP hlQ hsc hd1
  obtain ⟨hξeq, -⟩ := hres'
  have hCy : UntiltFieldIsValued Vp := hprem.2.2.2.2.1
  have hs1 : Ideal.span {jQ (cV.C.definingEquation p)} = Ideal.span {Q.ξ} := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.span_definingEquation_eq_span_untiltGenerator hCy hlQ
  have hs2 : Ideal.span {j''' (c''.C.definingEquation p)} = Ideal.span {Q.ξ} := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift.span_definingEquation_eq_span_untiltGenerator hCy hl''', hξeq]
  have est := RelativeCloseness.chartDistance_le_of_laurentCoords cV.C c''.C hlP.2.1 Q.dist hs1 hs2 hd1 hrel
  obtain ⟨R, hRA, hcen⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hprem.1).cen_ex (w := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.UntiltPointLocalSeminorm.toLocalSeminorm hCy Q') (A := c''.A)
    (fun a ha => (hl'''.1 a ha).1) (fun f hf => (hl'''.1 f hf).2)
  refine ⟨⟨R, c''.sub hRA, hcen⟩, c'', j'', j''', τ'', τ''', hl'', hl''', hsc'', ?_⟩
  simpa using lt_of_le_of_lt est hd'

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
