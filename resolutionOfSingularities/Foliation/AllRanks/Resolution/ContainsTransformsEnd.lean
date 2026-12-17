import Foliation.AllRanks.Resolution.ContainsTransformsInduction

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution TransformNear

namespace InvariantDrop

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway}
variable (D1 : DerivationDatum ci.chartRing) (q1 : Ideal ci.chartRing) [hq1 : q1.IsPrime]

theorem false_of_containsTransforms_full (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) (hb4 : AnyUniverse.FreeBasisAdaptedToContacts.{u}) (hd1 : AnyUniverse.ContactsLeRankAndRunExists.{u}) (h2 : AnyUniverse.InvariantIndependentOfContacts.{u})
    (hD1 : D1.IsLieDatum) (hR1 : D1.ideal ≤ q1) (hw : 1 ≤ ci.denominator) (hN : 1 ≤ ci.exponent)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hH1s : ∀ η ∈ ci.chartFields, ∃ m ∈ ci.chartRing, ci.actionLocal Dt η ci.radical = ci.radical * m)
    (hge : ¬ InvariantLexLt (D1.invariantAt q1) (List.ofFn ci.invariant))
    (Z : List ci.chartRing) (hZc : D1.IsContactSystem q1 Z) (hG : IsTransformedContactSystem D1 q1 Z) (hlen : Z.length = ci.numContacts)
    (hH1Gp : ∀ η ∈ Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci Z.length), TransformFormula.scaledField Δ 0 η ci ∈ ci.chartFields)
    (q : Ideal M) (hq : q = q1.comap (algebraMap M ci.chartRing)) (hTP : ContainsTransforms D1 q1 q Z)
    (hJ : ∃ u ∉ q, u * ci.radicand ∈ Δ.terminalRees q (ContactStages.contactsUpTo ci Z.length) ci.exponent) : False := by
  have hge' : (⊤ : WithTop ℚ) ≤ D1.nextStageInvariant q1 Z := by
    have := ContactLists.nextEntry_le_nextStageInvariant_of_not_invariantLexLt D1 q1 hd1 h2 hD1 hq1 hR1 (List.ofFn ci.invariant) hge Z hZc (invariantList_of_isTransformedContactSystem D1 q1 Z hG)
    rwa [hlen, nextEntry_ofFn_length] at this
  have haN : D1.nextStageInvariant q1 Z = ⊤ := top_le_iff.mp hge'
  have hapos : (0 : WithTop ℚ) < ⊤ := WithTop.coe_lt_top 0
  have hk : ((0 : ℕ) : ℚ) = ci.denominator * recipWithTop (⊤ : WithTop ℚ) := by simp [recipWithTop]
  have hA := h1a D1 q1 hD1 hq1 hR1 Z hZc ⊤ hapos
  set S' := D1.coeffGens (D1.fieldsVanishingOn Z) (D1.stageGens q1 Z) (recipWithTop ⊤)
  have hstep := fun θ (hθ : θ ∈ Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci Z.length)) =>
    act_transform_near_of_mem_G D1 q1 h1a h1b hb4 hD1 hR1 hext h hDD hH1s Z hZc hG ⊤ hapos le_top 0 θ hθ (hH1Gp θ hθ)
  have hbase : ∀ pr ∈ Δ.stageGens q (ContactStages.contactsUpTo ci Z.length), ∃ n : ℤ, (n : ℚ) = ci.denominator * pr.2 ∧
      TransformNear.MemNear ci q1 (reesOfGens S' pr.2) (chartTransform ci pr.1 n) := by
    intro pr hpr
    obtain ⟨n, hn, hNL⟩ := hTP pr hpr
    exact ⟨n, hn, TransformNear.memNear_mono (hA.1.2.1 pr.2) hNL⟩
  have hgens := memNear_chartTransform_rees_coeffGens (Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci Z.length)) (Δ.stageGens q (ContactStages.contactsUpTo ci Z.length)) S' (recipWithTop ⊤) 0 hk
    hstep hbase
  obtain ⟨u1, hu1, hJ1⟩ := hJ
  have hn : (((ci.denominator * ci.exponent : ℕ) : ℤ) : ℚ) = ci.denominator * (ci.exponent : ℚ) := by push_cast; ring
  obtain ⟨v', hv', m, hm, hmv⟩ := memNear_chartTransform_of_mem_rees (q1 := q1) hw _ S' hgens (ci.exponent : ℚ) _ hn _ hJ1
  have htr : chartTransform ci (u1 * ci.radicand) ((ci.denominator * ci.exponent : ℕ) : ℤ) = ci.toAdjoinRadicalAway u1 := by
    unfold chartTransform
    rw [_root_.map_mul, mul_assoc, ← BlowupChartTransforms.radical_pow, ← BlowupChartTransforms.radicalZpow_natCast, BlowupChartTransforms.radicalZpow_mul_radicalZpow_neg, mul_one]
  rw [htr] at hmv
  have hNT : FiltrationNontrivialAt q1 (D1.stageCoeffRees q1 Z ⊤) :=
    ((h1b D1 q1 hD1 hq1 hR1 Z hZc).2.2.1 ⊤ hapos).mpr hge'
  have hmq : m ∈ q1 := hNT _ (by exact_mod_cast (lt_of_lt_of_le one_pos (by exact_mod_cast hN))) hm
  have : m = v' * algebraMap M ci.chartRing u1 := Subtype.ext (by rw [hmv]; rfl)
  rw [this] at hmq
  rcases hq1.mem_or_mem hmq with h' | h'
  · exact hv' h'
  · apply hu1; rw [hq]; exact h'

end InvariantDrop

section

theorem chartInvLtWhereInvEq_of_prior (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) (hb4 : AnyUniverse.FreeBasisAdaptedToContacts.{u}) (hd1 : AnyUniverse.ContactsLeRankAndRunExists.{u}) (h2 : AnyUniverse.InvariantIndependentOfContacts.{u})
    (h7a : AnyUniverse.BlowupChartIsDatum.{u}) : ChartInvLtWhereInvEq.{u} := by
  intro M _ Δ r hr ci v hyp Dt hext D1 hC q1 hq1 hR1 heq
  subst hr
  have hyp' := hyp
  obtain ⟨hD, hw, hN, hv, -, hYx, -, -, hwa, -, hF, -, hRJ, -, -, hP⟩ := hyp
  have hC' := hC
  obtain ⟨h, hDD, -, hR⟩ := hC
  have hext' : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f) := fun i f => hext i f
  have hD1 := ChartDatum.isLieDatum_of_isChartDatum Dt D1 hC' hD hw hN hext'
  set q := q1.comap (algebraMap M ci.chartRing) with hqdef
  have hqp : q.IsPrime := Ideal.comap_isPrime _ _
  have hRq : Δ.ideal ≤ q := by
    intro f hf
    apply hR1
    rw [hR]
    exact ChartOverLowerInvariant.ideal_map_le_R1 ci Δ hw hRJ (Ideal.mem_map_of_mem _ hf)
  obtain ⟨hEq, hrun⟩ := (hP q hqp hRq).2.1 heq
  have hinvq := (h2 Δ q hD hqp hRq).2 ci.contactList hrun
  have hvq : Δ.invariantList q ci.contactList = List.ofFn ci.invariant := by rw [← hinvq.1, heq, hv]
  have haN := ContactStages.nextStageInvariant_contactsUpTo ci Δ q hrun hvq
  have hcontX : ∀ j ≤ ci.numContacts, Δ.IsContactSystem q (ContactStages.contactsUpTo ci j) :=
    fun j hj => ContactStages.isContactSystem_contactsUpTo ci Δ q hrun.1 (ci.numContacts - j) j (by omega)
  have ha1 : ∀ j : Fin ci.numContacts, 1 ≤ ci.invariant j := by
    intro j
    have := (h1b Δ q hD hqp hRq _ (hcontX j j.2.le)).2.2.2.1
    rw [haN j] at this
    exact_mod_cast (le_trans (le_max_right _ _) this)
  have hmono : ∀ (j : Fin ci.numContacts) (hj : j.val + 1 < ci.numContacts), ci.invariant j ≤ ci.invariant ⟨j.val + 1, hj⟩ := by
    intro j hj
    have := (h1b Δ q hD hqp hRq _ (hcontX (j.val + 1) hj.le)).2.2.2.1
    have e1 : Δ.stageInvariant q (ContactStages.contactsUpTo ci (j.val + 1)) = ((ci.invariant j : ℚ) : WithTop ℚ) := by
      rw [ContactStages.contactsUpTo_succ ci j.val j.2]
      exact haN j
    have e2 : Δ.nextStageInvariant q (ContactStages.contactsUpTo ci (j.val + 1)) = ((ci.invariant ⟨j.val + 1, hj⟩ : ℚ) : WithTop ℚ) :=
      haN ⟨j.val + 1, hj⟩
    rw [e1, e2] at this
    exact_mod_cast (le_trans (le_max_left _ _) this)
  obtain ⟨-, hH1s, hH1G, hH1Gp, -, hxM⟩ := h7a Δ rfl ci v hyp' Dt hext
  have hH1G' : ∀ j : Fin ci.numContacts, ∀ η ∈ Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci j), TransformFormula.scaledField Δ (ci.scaledWeight j) η ci ∈ ci.chartFields :=
    fun j η hη => hH1G j η hη
  have hYx' : ∀ l i, Δ.action (ci.transversalField l) (ci.contact i) = if l = i then 1 else 0 := fun l i => hYx l i
  rw [hv]
  by_contra hge
  have key : ∀ j ≤ ci.numContacts, ∃ Z : List ci.chartRing, Z.length = j ∧ D1.IsContactSystem q1 Z ∧
      InvariantDrop.IsTransformedContactSystem D1 q1 Z ∧ InvariantDrop.ContainsTransforms D1 q1 q Z := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨[], rfl, trivial, trivial, ?_⟩
      intro pr hpr
      rw [List.length_nil, ContactStages.contactsUpTo_zero] at hpr
      obtain ⟨hpr1, hpr2⟩ := hpr
      refine ⟨ci.denominator, by rw [hpr2]; simp, ?_⟩
      rw [hpr2]
      have hm := ChartOverLowerInvariant.transform_mem_chartRing_of_mem_Jr_one ci hw (hRJ _ hpr1)
      have hmR : (⟨_, hm⟩ : ci.chartRing) ∈ D1.ideal := by
        rw [hR]; exact Ideal.subset_span ⟨pr.1, hpr1, rfl⟩
      exact TransformNear.memNear_of_mem (q1 := q1) (fst_mem_rees_of_mem_gens (D1.stageGens q1 []) (p := (⟨_, hm⟩, 1)) ⟨hmR, rfl⟩ le_rfl)
    | succ j ih =>
      intro hj
      obtain ⟨Z, hZl, hZc, hG, hTP⟩ := ih (by omega)
      obtain ⟨z, hzc, hzG, hzT⟩ := InvariantDrop.containsTransforms_succ D1 q1 h1a h1b hb4 hd1 h2 hD1 hR1 hw hext' h hDD hH1s
        hH1G' hxM hYx' hwa q haN hcontX ha1 hmono hge Z hZc hG (by omega) hTP
      exact ⟨z :: Z, by simp [hZl], hzc, hzG, hzT⟩
  obtain ⟨Z, hZl, hZc, hG, hTP⟩ := key ci.numContacts le_rfl
  apply InvariantDrop.false_of_containsTransforms_full D1 q1 h1a h1b hb4 hd1 h2 hD1 hR1 hw hN hext' h hDD hH1s hge Z hZc hG hZl
    _ q hqdef hTP
  · obtain ⟨u1, hu1, h1⟩ := hEq.1 ci.exponent ci.radicand hF
    obtain ⟨u2, hu2, h2'⟩ := hinvq.2.1 ci.exponent _ h1
    refine ⟨u2 * u1, fun hin => (hqp.mem_or_mem hin).elim hu2 hu1, ?_⟩
    rw [hZl, ContactStages.contactsUpTo_p, mul_assoc]
    exact h2'
  · intro η hη
    rw [hZl, ContactStages.contactsUpTo_p] at hη
    have := hH1Gp η hη
    have e : TransformFormula.scaledField Δ 0 η ci = fun i => ci.toAdjoinRadicalAway (η (Fin.cast rfl.symm i)) := by
      funext i; simp [TransformFormula.scaledField]
    rw [e]; exact this

theorem invariantLexLt_inv_of_isChartDatum_of_prior (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) (hb4 : AnyUniverse.FreeBasisAdaptedToContacts.{u}) (hd1 : AnyUniverse.ContactsLeRankAndRunExists.{u}) (h2 : AnyUniverse.InvariantIndependentOfContacts.{u})
    (h3 : AnyUniverse.InvariantBaseChange.{u}) (h7a : AnyUniverse.BlowupChartIsDatum.{u}) : AnyUniverse.InvariantDropsOnBlowupChart.{u} :=
  invariantLexLt_inv_of_chartInvLtWhereInvEq h3 (chartInvLtWhereInvEq_of_prior h1a h1b hb4 hd1 h2 h7a)

end

end Foliation.AllRanks.Resolution

end
