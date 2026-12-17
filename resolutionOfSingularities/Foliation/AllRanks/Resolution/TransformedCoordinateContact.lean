import Foliation.AllRanks.Resolution.BlowupChartDatumIsDatum

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {v : List ℚ}
  (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway)

lemma wa_zero_eq_w_of_a_eq_one (hH : ci.ChartHypotheses Δ rfl v) (h0 : 0 < ci.numContacts) (ha : ci.invariant ⟨0, h0⟩ = 1) : ci.scaledWeight ⟨0, h0⟩ = ci.denominator := by
  obtain ⟨-, -, -, -, -, -, -, -, hwa, -⟩ := hH
  have := hwa ⟨0, h0⟩
  rw [ha, div_one] at this
  exact_mod_cast this

lemma x'_zero_mul_radical_pow_w (hH : ci.ChartHypotheses Δ rfl v) (h0 : 0 < ci.numContacts) (ha : ci.invariant ⟨0, h0⟩ = 1) :
    ci.chartContact ⟨0, h0⟩ * ci.radical ^ ci.denominator = ci.toAdjoinRadicalAway (ci.contact ⟨0, h0⟩) := by
  rw [BlowupChartData.chartContact, wa_zero_eq_w_of_a_eq_one hH h0 ha, BlowupChartRing.radicalZpow_neg_natCast, mul_assoc, ← mul_pow, BlowupChartRing.radicalInv_mul_radical, one_pow, mul_one]

lemma chartBasis_zero_eq_kummerRootPowSmulField_Y (hH : ci.ChartHypotheses Δ rfl v) (h0 : 0 < ci.numContacts) (ha : ci.invariant ⟨0, h0⟩ = 1) :
    ci.chartBasis (Fin.castAdd ci.complementRank ⟨0, h0⟩) = kummerRootPowSmulField ci ci.denominator (ci.transversalField ⟨0, h0⟩) := by
  rw [chartBasis_eq_kummerRootPowSmulField]
  simp only [blowupBasisExponent, blowupBasisField, Fin.addCases_left, wa_zero_eq_w_of_a_eq_one hH h0 ha]

lemma actionLocal_chartBasis_zero_x'_zero_eq_one_sub (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (h0 : 0 < ci.numContacts) (ha : ci.invariant ⟨0, h0⟩ = 1) :
    ∃ m ∈ ci.chartRing, ci.actionLocal Dt (ci.chartBasis (Fin.castAdd ci.complementRank ⟨0, h0⟩)) (ci.chartContact ⟨0, h0⟩) =
      1 - (ci.denominator : ci.AdjoinRadicalAway) * ci.chartContact ⟨0, h0⟩ * m := by
  obtain ⟨-, m, hm, hs⟩ := actionLocal_chartBasis_preserves_chartRing_and_radical_dvd Dt hH hE (Fin.castAdd ci.complementRank ⟨0, h0⟩)
  refine ⟨m, hm, ?_⟩
  rw [chartBasis_zero_eq_kummerRootPowSmulField_Y hH h0 ha] at hs ⊢
  have hw := hyp_one_le_weight hH
  have e0 := congrArg (ci.actionLocal Dt (kummerRootPowSmulField ci ci.denominator (ci.transversalField ⟨0, h0⟩))) (x'_zero_mul_radical_pow_w hH h0 ha)
  rw [actionLocal_apply_mul, actionLocal_apply_pow, hs, actionLocal_kummerRootPowSmulField_ι Δ ci Dt hE, hyp_act_Y_x_eq_ite hH, if_pos rfl, _root_.map_one, mul_one] at e0
  have hsw : ci.radical ^ (ci.denominator - 1) * ci.radical = ci.radical ^ ci.denominator := by
    rw [← pow_succ]; congr 1; omega
  have key : ci.radical ^ ci.denominator * ci.actionLocal Dt (kummerRootPowSmulField ci ci.denominator (ci.transversalField ⟨0, h0⟩)) (ci.chartContact ⟨0, h0⟩) =
      ci.radical ^ ci.denominator * (1 - (ci.denominator : ci.AdjoinRadicalAway) * ci.chartContact ⟨0, h0⟩ * m) := by
    linear_combination e0 - ((ci.denominator : ci.AdjoinRadicalAway) * ci.chartContact ⟨0, h0⟩ * m) * hsw
  exact ((BlowupChartRing.isUnit_radical ci).pow ci.denominator).mul_left_cancel key

theorem x'_zero_mem_R_nextStageInvariant_eq_one_isContactSystem (hH : ci.ChartHypotheses Δ rfl v) (h0 : 0 < ci.numContacts) (hx0 : ci.contact ⟨0, h0⟩ ∈ Δ.ideal)
    (ha : ci.invariant ⟨0, h0⟩ = 1) (hE : ci.IsActionExtension Δ rfl Dt) (D1 : DerivationDatum ci.chartRing)
    (hC : ci.IsChartDatum Δ rfl Dt D1) (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (q1 : Ideal ci.chartRing)
    (hq1 : q1.IsPrime) (hR : D1.ideal ≤ q1) (hq : (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) ∈ q1) :
    (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) ∈ D1.ideal ∧ D1.nextStageInvariant q1 [] = 1 ∧
      D1.IsContactSystem q1 [⟨ci.chartContact ⟨0, h0⟩, hx⟩] := by
  obtain ⟨h, hD, -, hRR⟩ := hC
  set X' : ci.chartRing := ⟨ci.chartContact ⟨0, h0⟩, hx⟩ with hX'
  have hXR : X' ∈ D1.ideal := by
    rw [hRR]
    apply Ideal.subset_span
    refine ⟨ci.contact ⟨0, h0⟩, hx0, ?_⟩
    show ci.chartContact ⟨0, h0⟩ = _
    rw [BlowupChartData.chartContact, wa_zero_eq_w_of_a_eq_one hH h0 ha]
  let i0 : Fin D1.rank := Fin.cast h.symm (Fin.castAdd ci.complementRank ⟨0, h0⟩)
  let θ : Fin D1.rank → ci.chartRing := Pi.single i0 1
  obtain ⟨m, hm, hact⟩ := actionLocal_chartBasis_zero_x'_zero_eq_one_sub Dt hH hE h0 ha
  have hθ : ((D1.action θ X' : ci.chartRing) : ci.AdjoinRadicalAway) = 1 - (ci.denominator : ci.AdjoinRadicalAway) * ci.chartContact ⟨0, h0⟩ * m := by
    rw [act_piSingle_one_eq_D D1 i0 X', hD i0 X']
    have hi : Fin.cast h i0 = Fin.castAdd ci.complementRank ⟨0, h0⟩ := Fin.ext (by simp [i0])
    rw [hi]
    exact hact
  have hnq : D1.action θ X' ∉ q1 := by
    intro hin
    have hzm : (ci.denominator : ci.AdjoinRadicalAway) * m ∈ ci.chartRing := ci.chartRing.mul_mem (ci.chartRing.natCast_mem _) hm
    have h1 : (1 : ci.chartRing) = D1.action θ X' + X' * ⟨(ci.denominator : ci.AdjoinRadicalAway) * m, hzm⟩ := by
      apply Subtype.ext
      show (1 : ci.AdjoinRadicalAway) = ((D1.action θ X' : ci.chartRing) : ci.AdjoinRadicalAway) + ci.chartContact ⟨0, h0⟩ * ((ci.denominator : ci.AdjoinRadicalAway) * m)
      rw [hθ]; ring
    have : (1 : ci.chartRing) ∈ q1 := by
      rw [h1]; exact q1.add_mem hin (q1.mul_mem_right _ hq)
    exact hq1.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hθG : θ ∈ D1.fieldsVanishingOn [] := by simp [DerivationDatum.fieldsVanishingOn]
  have hS : (X', (1 : ℚ)) ∈ D1.stageGens q1 [] := by
    show X' ∈ D1.ideal ∧ (1 : ℚ) = 1
    exact ⟨hXR, rfl⟩
  have hratio : IsLeast (D1.orderRatios (D1.fieldsVanishingOn []) (D1.stageGens q1 []) q1) 1 := by
    constructor
    · refine ⟨X', 1, 1, hS, ⟨D1.action θ X', ?_, hnq⟩, by norm_num⟩
      simp only [DerivationDatum.iteratedActions, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨θ, hθG, X', rfl, rfl⟩
    · rintro ρ ⟨g, b, k, hgb, ⟨y, hy, hyq⟩, rfl⟩
      obtain ⟨hg, hb⟩ : g ∈ D1.ideal ∧ b = 1 := hgb
      subst hb
      cases k with
      | zero =>
        simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy
        subst hy
        exact absurd (hR hg) hyq
      | succ k =>
        push_cast
        rw [div_one]
        have : (0 : ℚ) ≤ k := Nat.cast_nonneg k
        linarith
  have haN : D1.nextStageInvariant q1 [] = ((1 : ℚ) : WithTop ℚ) := by
    have hex : ∃ ρ, IsLeast (D1.orderRatios (D1.fieldsVanishingOn []) (D1.stageGens q1 []) q1) ρ := ⟨1, hratio⟩
    simp only [DerivationDatum.nextStageInvariant, DerivationDatum.nextInvariant]
    rw [dif_pos hex]
    rw [(Classical.choose_spec hex).unique hratio]
  refine ⟨hXR, by rw [haN]; rfl, ?_⟩
  refine ⟨trivial, by rw [haN]; exact WithTop.coe_ne_top, ?_, θ, hθG, hnq⟩
  rw [haN]
  have hrc : recipWithTop ((1 : ℚ) : WithTop ℚ) = 1 / 1 := rfl
  simp only [DerivationDatum.stageCoeffRees, hrc]
  apply fst_mem_rees_of_mem_gens _ _ (by norm_num : (1 : ℚ) / 1 ≤ ((X', (1 : ℚ)) : ci.chartRing × ℚ).2)
  refine ⟨X', 1, 0, hS, ?_, by norm_num, by norm_num⟩
  simp [DerivationDatum.iteratedActions]

end

theorem transformedCoordinate_mem_R_nextStageInvariant_eq_one_isContactSystem : ∀ {M : Type u} [CommRing M] (Δ : DerivationDatum M) {r : ℕ} (hr : Δ.rank = r)
    (ci : BlowupChartData M r) (v : List ℚ) (h0 : 0 < ci.numContacts),
    ci.ChartHypotheses Δ hr v → ci.contact ⟨0, h0⟩ ∈ Δ.ideal → ci.invariant ⟨0, h0⟩ = 1 →
    (∀ Dt : Fin r → IntDerivation ci.AdjoinRadicalAway, ci.IsActionExtension Δ hr Dt → ∀ D1 : DerivationDatum ci.chartRing, ci.IsChartDatum Δ hr Dt D1 →
      ∀ hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing, ∀ q1 : Ideal ci.chartRing, q1.IsPrime → D1.ideal ≤ q1 →
        (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) ∈ q1 →
        (⟨ci.chartContact ⟨0, h0⟩, hx⟩ : ci.chartRing) ∈ D1.ideal ∧ D1.nextStageInvariant q1 [] = 1 ∧
          D1.IsContactSystem q1 [⟨ci.chartContact ⟨0, h0⟩, hx⟩]) := by
  intro M _ Δ r hr ci v h0 hH hx0 ha Dt hE D1 hC hx q1 hq1 hR hq
  subst hr
  exact x'_zero_mem_R_nextStageInvariant_eq_one_isContactSystem Dt hH h0 hx0 ha hE D1 hC hx q1 hq1 hR hq

end Foliation.AllRanks.Resolution

end
