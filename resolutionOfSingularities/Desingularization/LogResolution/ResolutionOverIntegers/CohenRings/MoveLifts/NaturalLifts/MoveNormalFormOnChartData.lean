import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.BaseLogLiftValuation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.TwistedPointIdealNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.TwistedMoveLift in
theorem moveNormalFormOnChartData_of_existsTwistedPoint (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hTw : ExistsTwistedUntiltPointOfStandingHyp Λ p κ red s t φ) (hBS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ)
    (hNV : NormalizedBlowupIsVariety Λ) : MoveNormalFormOnChartDataUnderPointHyp Λ p κ red s t φ := by
  intro hW K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hs
  intro r' R D P Q jP τP hP hChartLiftP hM
  have hN : 1 ≤ N := hs.1
  have hAC : MonicPolynomialsHaveRoots Vp := hs.2.1
  have hStd : StandingHypotheses p F₀ X' V Vp N := hs.2.2.1
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨W, ⟨J, hJ, hWJ⟩, hVW⟩ := hStd.2.2.2
  have hWv : IsNormalVariety W := by
    rw [hWJ]; exact (hNV K' l X'.F X'.F.X J X'.F.var X'.F.inv hJ.1 hJ.2.1).1
  have hVn : V ⊆ normalizedBlowup X'.F.X J := hWJ ▸ hVW.1
  obtain ⟨hQV, jQ, τQ, hLQ, hτ⟩ := mem_untiltTube_and_exists_isChartLift_of_isMove hC hAC hStd hWv hVW.1 D.c hP hChartLiftP hM
  obtain ⟨-, -, hball, htilt⟩ := hM
  choose vb cr htP htQ hcr using htilt
  have hcr' : ∀ i, Vp.v (cr i - 1) < 1 := fun i => by simpa using hcr i
  have hcu : ∀ i, IsUnit (cr i) := fun i => Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_of_v_eq_one Vp (v_eq_one_of_v_sub_one_lt_one Vp (hcr' i))
  let γ : Fin l → Oˣ := fun i => (hcu i).unit⁻¹
  have hγc : ∀ i, (γ i : O) * cr i = 1 := fun i => IsUnit.val_inv_mul (hcu i)
  have hγ : ∀ i, Vp.v ((γ i : O) - 1) < 1 := by
    intro i
    have e : (γ i : O) - 1 = (γ i : O) * (1 - cr i) := by rw [mul_sub, mul_one, hγc]
    rw [e, map_mul, Valuation.map_sub_swap]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one _)) (hcr' i)
  obtain ⟨Q₀, hξ0, -, -, -, hhom⟩ := hTw hW K K' F₀ N X' V O Vp hs Q γ hQV.1 hγ
  obtain ⟨jQ₀, hjc, hLjc⟩ := exists_twisted_isLift D.𝒢
    (fun i => Units.map (WittVector.teichmuller p : O →* WittVector p O) (γ i)) hLQ.2.1
  have hjc' : ∀ u s, s ∈ D.𝒢.𝒜 u → jQ₀ s = (teichmullerCharacter p γ u : WittVector p O) * jQ s := hjc
  have hLQ₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q₀ jQ₀ τQ :=
    isChartLift_of_twisted_isLift D.c X'.F.G D.inv D.𝒢 D.hσ hC hξ0 γ (fun u f hf => (hhom u f hf).1) (fun u f hf => (hhom u f hf).2.1)
      (fun u f hf h h₀ x e => ((hhom u f hf).2.2 h h₀ x).1 e) hLQ hjc' hLjc
  have htQ₀ : ∀ a, IsTiltAt Q₀ (X'.v a) (vb a) := by
    intro a
    obtain ⟨h, e⟩ := htQ a
    have hdv := X'.degv a
    have h₀ := (hhom _ _ hdv).1.2 h
    refine ⟨h₀, ?_⟩
    rw [((hhom _ _ hdv).2.2 h h₀ _).1 e, teichmullerCharacter_single, ← map_mul]
    congr 3
    linear_combination (vb a) * hγc a
  have hBaseChartLift := isChartLift_baseChart_comp D hChartLiftP
  have hLQB := isChartLift_baseChart_comp D hLQ
  have hsepF : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace F₀.X := fun R hR R' hR' O hO d d' => F₀.var.2 R hR R' hR' O hO d d'
  have hu := untiltIdealNorm_le_of_isChartLift hC X'.F hVn D.c hChartLiftP
  have hu0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := Real.sSup_nonneg fun x ⟨R, _, hc, f, hf, ht⟩ => by
    rw [ht]; exact LiftSpecialization.seminorm_nonneg hC P f
  have hπ1 : Vp.v (∏ i, τP i ^ D.c.C.α i) < 1 := hChartLiftP.2.1.2.2
  have hrle : Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P ^ N) ≤ Vp.v (∏ i, τP i ^ D.c.C.α i) ^ N := by
    rw [Real.toNNReal_le_iff_le_coe]; push_cast; exact pow_le_pow_left₀ hu0 hu N
  obtain ⟨j', τ', hLQ', hsc', hd'⟩ := hBS K K' p O Vp hAC hC F₀.π F₀.X hsepF (IsScalarTower.toAlgHom Λ K K') D.cB P Q
    (jP.comp D.B.L.Φ) _ _ true hBaseChartLift (hrle.trans (pow_le_one₀ zero_le hπ1.le)) (by simp) hball
  rw [if_pos rfl] at hd'
  have hspQ' : Ideal.span {(jQ.comp D.B.L.Φ) (D.cB.C.definingEquation p)} = Ideal.span {j' (D.cB.C.definingEquation p)} := by
    rw [span_definingEquation_eq_span_untiltGenerator hC hLQB, span_definingEquation_eq_span_untiltGenerator hC hLQ']
  have hdiff : ∀ s, (jQ.comp D.B.L.Φ) s - j' s ∈ Ideal.span {j' (D.cB.C.definingEquation p)} := fun s => by
    rw [span_definingEquation_eq_span_untiltGenerator hC hLQ']; exact sub_mem_span_untiltGenerator_of_isChartLift hC hLQ' hLQB s
  have hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D.cB.C (jP.comp D.B.L.Φ) (jQ.comp D.B.L.Φ) :=
    ClosedMoveSupremum.isNear_trans hsc' (isNear_of_sub_mem_span_definingEquation Vp fun s => by rw [span_definingEquation_eq_span_untiltGenerator hC hLQB]; exact sub_mem_span_untiltGenerator_of_isChartLift hC hLQ' hLQB s)
  have hdlt : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D.cB.C (jP.comp D.B.L.Φ) (jQ.comp D.B.L.Φ) <
      Vp.v (∏ i, (fun i => ∏ l, τP l ^ D.B.L.a i l) i ^ D.cB.C.α i) ^ N := by
    rw [chartDistance_congr_right Vp D.cB.C hLQ'.2.1 hspQ' hdiff, v_prod_baseLogLift_exponent_eq Vp D.B hChartLiftP.2.1]
    exact lt_of_lt_of_le hd' hrle
  obtain ⟨β, hβ, j'', hmv'', hrel''⟩ := nearPointIsMove Vp D.cB.n D.cB.S hAC D.cB.C N (jP.comp D.B.L.Φ)
    (jQ.comp D.B.L.Φ) _ _ hN hBaseChartLift.2.1 hLQB.2.1 hsc hdlt
  refine ⟨β, hβ, Q₀, jQ₀, τQ, hLQ₀, ?_, ?_⟩
  · intro jβ jQ₁ τQ₁ hmv hdist hL₁ hS₁
    have hrel : ∀ i, jβ (D.cB.C.coord i) - (jQ.comp D.B.L.Φ) (D.cB.C.coord i) ∈ Ideal.span {Q.ξ} := by
      intro i
      rw [hmv.2 i, ← hmv''.2 i, ← span_definingEquation_eq_span_untiltGenerator hC hLQB]
      exact hrel'' _
    have hLB₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.cB (IsScalarTower.toAlgHom Λ K K') Q (jQ₀.comp D.B.L.Φ) _ :=
      isChartLift_base_of_twist (X' := X') γ hhom (isChartLift_baseChart_comp D hLQ₀)
    have htw : ∀ sB, jQ₀ (D.B.L.Φ sB) - jQ (D.B.L.Φ sB) ∈ Ideal.span {Q.ξ} := fun sB => by
      have := sub_mem_span_untiltGenerator_of_isChartLift hC hLQB hLB₀ sB
      rwa [RingHom.comp_apply, RingHom.comp_apply] at this
    have hS := isSimilar_twisted_of_isMoveLift hC D hChartLiftP hLQ hLQ₀ hτ hξ0
      htw vb htP htQ₀ hmv hsc
      (isLift_of_isMoveLift Vp D.cB.C hN hBaseChartLift.2.1 (fun b => (hβ b).le) hmv) hrel
    exact isNear_and_chartDistance_le_of_isSimilar hAC hN D hChartLiftP hLQ₀ hτ (fun b => (hβ b).le) hmv hS hL₁ hS₁
  · intro Q' r strict hr1 hsr hQ'V hball'
    have hsepV : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace V := fun R hR R' hR' O hO d d' =>
      hWv.2 R (hVW.1 hR) R' (hVW.1 hR') O hO d d'
    obtain ⟨jQ', τQ', hLQ'', hscQ, hdQ⟩ := hBS K' K' p O Vp hAC hC (pullback X'.F.X X'.F.π) V hsepV
      (AlgHom.id Λ K') D.c Q Q' jQ τQ r strict hLQ hr1 hsr hball'
    obtain ⟨Q₀', hξ0', -, hV0', hX0', hhom'⟩ := hTw hW K K' F₀ N X' V O Vp hs Q' γ hQ'V.1 hγ
    obtain ⟨jQ₀', hjc2, hLjc2⟩ := exists_twisted_isLift D.𝒢
      (fun i => Units.map (WittVector.teichmuller p : O →* WittVector p O) (γ i)) hLQ''.2.1
    have hjc2' : ∀ u s, s ∈ D.𝒢.𝒜 u → jQ₀' s = (teichmullerCharacter p γ u : WittVector p O) * jQ' s := hjc2
    have hLQ₀' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q₀' jQ₀' τQ' :=
      isChartLift_of_twisted_isLift D.c X'.F.G D.inv D.𝒢 D.hσ hC hξ0' γ (fun u f hf => (hhom' u f hf).1) (fun u f hf => (hhom' u f hf).2.1)
        (fun u f hf h h₀ x e => ((hhom' u f hf).2.2 h h₀ x).1 e) hLQ'' hjc2' hLjc2
    have hI := chartDistance_eq_and_isNear_of_twist D.𝒢 _ hLQ''.2.1 hLjc hLjc2 hjc hjc2
    refine ⟨Q₀', ⟨D.c, jQ₀, jQ₀', τQ, τQ', hLQ₀, hLQ₀', hI.2 hscQ, by rw [hI.1]; exact hdQ⟩, hV0'.2 hQ'V,
      fun P' hmove => isMove_of_isMove_twist γ cr hγc hcr' hX0' hhom' hmove⟩

theorem moveNormalFormOnChartDataUnderPointHyp (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hBS : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated Λ) (hNV : NormalizedBlowupIsVariety Λ) : MoveNormalFormOnChartDataUnderPointHyp Λ p κ red s t φ :=
  moveNormalFormOnChartData_of_existsTwistedPoint Λ p κ red s t φ (existsTwistedUntiltPointOfStandingHyp Λ p κ red s t φ) hBS hNV

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
