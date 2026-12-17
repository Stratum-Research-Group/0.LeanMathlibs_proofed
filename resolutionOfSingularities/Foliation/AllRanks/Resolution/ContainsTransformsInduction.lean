import Foliation.AllRanks.Resolution.TransformedContactSystems
import Foliation.AllRanks.Resolution.InvariantDropReduction

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution TransformNear

namespace InvariantDrop

variable {M : Type u} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway}

def ContainsTransforms (D1 : DerivationDatum ci.chartRing) (q1 : Ideal ci.chartRing) (q : Ideal M) (Z : List ci.chartRing) : Prop :=
  ∀ pr ∈ Δ.stageGens q (ContactStages.contactsUpTo ci Z.length), ∃ n : ℤ, (n : ℚ) = ci.denominator * pr.2 ∧
    TransformNear.MemNear ci q1 (D1.stageRees q1 Z pr.2) (chartTransform ci pr.1 n)

variable (D1 : DerivationDatum ci.chartRing) (q1 : Ideal ci.chartRing) [hq1 : q1.IsPrime]

lemma actionLocal_scaledField_mul_x' (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (k : ℕ) (θ : Fin Δ.rank → M) (u : ci.AdjoinRadicalAway)
    (m : Fin ci.numContacts) :
    ci.actionLocal Dt (TransformFormula.scaledField Δ k θ ci) (u * ci.chartContact m) =
      u * (ci.toAdjoinRadicalAway (Δ.action θ (ci.contact m)) * ci.radicalZpow (-((ci.scaledWeight m : ℤ) - k))) +
        ci.chartContact m * (-((ci.scaledWeight m : ci.AdjoinRadicalAway)) * (ci.actionLocal Dt (TransformFormula.scaledField Δ k θ ci) ci.radical * ci.radicalInv) * u +
          ci.actionLocal Dt (TransformFormula.scaledField Δ k θ ci) u) := by
  rw [TransformFormula.actionLocal_mul]
  have hs := TransformFormula.actionLocal_scaledField_transform Δ ci Dt hext k θ (ci.contact m) (ci.scaledWeight m)
  have hx'eq : ci.chartContact m = ci.toAdjoinRadicalAway (ci.contact m) * ci.radicalZpow (-(ci.scaledWeight m : ℤ)) := rfl
  rw [hx'eq, hs]
  push_cast
  ring

lemma nextEntry_ofFn_of_lt (j : ℕ) (hj : j < ci.numContacts) :
    ContactLists.nextEntry (List.ofFn ci.invariant) j = ((ci.invariant ⟨j, hj⟩ : ℚ) : WithTop ℚ) := by
  unfold ContactLists.nextEntry
  rw [List.drop_eq_getElem_cons (by simpa using hj)]
  simp

lemma nextEntry_ofFn_length : ContactLists.nextEntry (List.ofFn ci.invariant) ci.numContacts = ⊤ := by
  unfold ContactLists.nextEntry
  rw [List.drop_eq_nil_of_le (by simp)]

theorem containsTransforms_succ (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) (hb4 : AnyUniverse.FreeBasisAdaptedToContacts.{u}) (hd1 : AnyUniverse.ContactsLeRankAndRunExists.{u}) (h2 : AnyUniverse.InvariantIndependentOfContacts.{u})
    (hD1 : D1.IsLieDatum) (hR1 : D1.ideal ≤ q1) (hw : 1 ≤ ci.denominator)
    (hext : ∀ i f, Dt i (ci.toAdjoinRadicalAway f) = ci.toAdjoinRadicalAway (Δ.derivation i f)) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hDD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hH1s : ∀ η ∈ ci.chartFields, ∃ m ∈ ci.chartRing, ci.actionLocal Dt η ci.radical = ci.radical * m)
    (hH1G : ∀ j : Fin ci.numContacts, ∀ η ∈ Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci j), TransformFormula.scaledField Δ (ci.scaledWeight j) η ci ∈ ci.chartFields)
    (hxM : ∀ l, ci.chartContact l ∈ ci.chartRing)
    (hYx : ∀ l i, Δ.action (ci.transversalField l) (ci.contact i) = if l = i then 1 else 0)
    (hwa : ∀ l, (ci.scaledWeight l : ℚ) = ci.denominator / ci.invariant l)
    (q : Ideal M) (haN : ∀ j : Fin ci.numContacts, Δ.nextStageInvariant q (ContactStages.contactsUpTo ci j) = ((ci.invariant j : ℚ) : WithTop ℚ))
    (hcontX : ∀ j ≤ ci.numContacts, Δ.IsContactSystem q (ContactStages.contactsUpTo ci j))
    (ha1 : ∀ j : Fin ci.numContacts, 1 ≤ ci.invariant j)
    (hmono : ∀ (j : Fin ci.numContacts) (hj : j.val + 1 < ci.numContacts), ci.invariant j ≤ ci.invariant ⟨j.val + 1, hj⟩)
    (hge : ¬ InvariantLexLt (D1.invariantAt q1) (List.ofFn ci.invariant))
    (Z : List ci.chartRing) (hZc : D1.IsContactSystem q1 Z) (hG : IsTransformedContactSystem D1 q1 Z) (hlen : Z.length < ci.numContacts)
    (hTP : ContainsTransforms D1 q1 q Z) :
    ∃ z, D1.IsContactSystem q1 (z :: Z) ∧ IsTransformedContactSystem D1 q1 (z :: Z) ∧ ContainsTransforms D1 q1 q (z :: Z) := by
  set j := Z.length with hjdef
  set ja : Fin ci.numContacts := ⟨j, hlen⟩
  set a : WithTop ℚ := ((ci.invariant ja : ℚ) : WithTop ℚ) with hadef
  have ha1' : (1 : ℚ) ≤ ci.invariant ja := ha1 ja
  have hapos : (0 : WithTop ℚ) < a := by
    rw [hadef]; exact_mod_cast (lt_of_lt_of_le one_pos ha1')
  have hrec : recipWithTop a = 1 / ci.invariant ja := rfl
  have hrpos : (0 : ℚ) < recipWithTop a := by rw [hrec]; positivity
  have hge' : a ≤ D1.nextStageInvariant q1 Z := by
    have := ContactLists.nextEntry_le_nextStageInvariant_of_not_invariantLexLt D1 q1 hd1 h2 hD1 hq1 hR1 (List.ofFn ci.invariant) hge Z hZc (invariantList_of_isTransformedContactSystem D1 q1 Z hG)
    rwa [nextEntry_ofFn_of_lt j hlen] at this
  have haZ : D1.stageInvariant q1 Z ≤ a := by
    rcases hZ : Z with _ | ⟨z', Z'⟩
    · show (1 : WithTop ℚ) ≤ a
      rw [hadef]; exact_mod_cast ha1'
    · rw [hZ] at hG hjdef
      obtain ⟨-, hZ', haZ', -⟩ := hG
      show D1.nextStageInvariant q1 Z' ≤ a
      rw [haZ', hadef]
      have hj' : j = Z'.length + 1 := by rw [hjdef]; simp
      have := hmono ⟨Z'.length, hZ'⟩ (by simp; omega)
      have e : (⟨Z'.length + 1, by omega⟩ : Fin ci.numContacts) = ja := by ext; simp [ja, hj']
      rw [e] at this
      exact_mod_cast this
  have hk : ((ci.scaledWeight ja : ℕ) : ℚ) = ci.denominator * recipWithTop a := by
    rw [hwa, hrec]; ring
  have hA := h1a D1 q1 hD1 hq1 hR1 Z hZc a hapos
  set S' := D1.coeffGens (D1.fieldsVanishingOn Z) (D1.stageGens q1 Z) (recipWithTop a)
  have hstep := fun θ (hθ : θ ∈ Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci j)) =>
    act_transform_near_of_mem_G D1 q1 h1a h1b hb4 hD1 hR1 hext h hDD hH1s Z hZc hG a hapos haZ (ci.scaledWeight ja) θ hθ
      (hH1G ja θ hθ)
  have hbase : ∀ pr ∈ Δ.stageGens q (ContactStages.contactsUpTo ci j), ∃ n : ℤ, (n : ℚ) = ci.denominator * pr.2 ∧
      TransformNear.MemNear ci q1 (reesOfGens S' pr.2) (chartTransform ci pr.1 n) := by
    intro pr hpr
    obtain ⟨n, hn, hNL⟩ := hTP pr hpr
    exact ⟨n, hn, TransformNear.memNear_mono (hA.1.2.1 pr.2) hNL⟩
  have hgens := memNear_chartTransform_rees_coeffGens (Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci j)) (Δ.stageGens q (ContactStages.contactsUpTo ci j)) S' (recipWithTop a) (ci.scaledWeight ja) hk hstep hbase
  have hSsucc : Δ.stageGens q (ContactStages.contactsUpTo ci (j + 1)) = Δ.coeffGens (Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci j)) (Δ.stageGens q (ContactStages.contactsUpTo ci j)) (recipWithTop a) := by
    rw [ContactStages.contactsUpTo_succ ci j hlen]
    show Δ.coeffGens _ _ (recipWithTop (Δ.nextStageInvariant q (ContactStages.contactsUpTo ci j))) = _
    rw [haN ja]

  have hxj : ci.contact ja ∈ reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci j)) (Δ.stageGens q (ContactStages.contactsUpTo ci j)) (recipWithTop a)) (recipWithTop a) := by
    have hc := hcontX (j + 1) hlen
    rw [ContactStages.contactsUpTo_succ ci j hlen] at hc
    have := hc.2.2.1
    rw [show Δ.nextStageInvariant q (ContactStages.contactsUpTo ci j) = a from haN ja] at this
    exact this
  have hk' : (((ci.scaledWeight ja : ℕ) : ℤ) : ℚ) = ci.denominator * recipWithTop a := by push_cast; exact hk
  obtain ⟨u, hu, z, hz, hzu⟩ := memNear_chartTransform_of_mem_rees (q1 := q1) hw _ S' hgens (recipWithTop a) _ hk' _ hxj
  have hzu' : (z : ci.AdjoinRadicalAway) = (u : ci.AdjoinRadicalAway) * ci.chartContact ja := hzu
  have hNT : FiltrationNontrivialAt q1 (D1.stageCoeffRees q1 Z a) :=
    ((h1b D1 q1 hD1 hq1 hR1 Z hZc).2.2.1 a hapos).mpr hge'

  have hxq : ∀ (m : Fin ci.numContacts) (u' z' : ci.chartRing), u' ∉ q1 → (z' : ci.AdjoinRadicalAway) = (u' : ci.AdjoinRadicalAway) * ci.chartContact m →
      z' ∈ q1 → (⟨ci.chartContact m, hxM m⟩ : ci.chartRing) ∈ q1 := by
    intro m u' z' hu' hz' hzq
    have : z' = u' * ⟨ci.chartContact m, hxM m⟩ := Subtype.ext (by rw [hz']; rfl)
    rw [this] at hzq
    exact (hq1.mem_or_mem hzq).resolve_left hu'
  have hxjq : (⟨ci.chartContact ja, hxM ja⟩ : ci.chartRing) ∈ q1 := hxq ja u z hu hzu' (hNT _ hrpos hz)

  set T := TransformFormula.scaledField Δ (ci.scaledWeight ja) (ci.transversalField ja) ci with hTdef
  have hT : T ∈ ci.chartFields := by
    have : T = ci.chartBasis (Fin.castAdd ci.complementRank ja) := by
      funext i; simp [T, TransformFormula.scaledField, BlowupChartData.chartBasis]
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨mL, hmL, hsm⟩ := hH1s T hT
  have hl : ci.actionLocal Dt T ci.radical * ci.radicalInv ∈ ci.chartRing := by
    rw [hsm, mul_right_comm, BlowupChartTransforms.radical_mul_radicalInv, one_mul]; exact hmL
  set L : ci.chartRing := ⟨_, hl⟩
  obtain ⟨ηT, hηT⟩ := exists_act_eq_actionLocal_of_mem_chartFields (Dt := Dt) D1 h hDD hT
  obtain ⟨u0, hu0, Y, -, hYz, -⟩ := hb4 D1 q1 hD1 hq1 hR1 Z hZc
  letI : SMul ci.chartRing (Fin D1.rank → ci.chartRing) := ⟨fun a f i => a * f i⟩
  set θ2 : Fin D1.rank → ci.chartRing :=
    (u0 • ηT : Fin D1.rank → ci.chartRing) -
      ∑ i, (D1.action ηT (Z.get i) • Y i : Fin D1.rank → ci.chartRing) with hθ2
  have hθ2G : θ2 ∈ D1.fieldsVanishingOn Z := by
    intro x hx
    obtain ⟨l, rfl⟩ := List.get_of_mem hx
    rw [hθ2, act_sub_left, act_smul_left, act_sum_left]
    simp only [act_smul_left, hYz]
    simp [Finset.sum_ite_eq', mul_comm]

  have hηux : ∀ (m : Fin ci.numContacts) (u' : ci.chartRing) (z' : ci.chartRing), (z' : ci.AdjoinRadicalAway) = (u' : ci.AdjoinRadicalAway) * ci.chartContact m →
      ∃ c : ci.chartRing, D1.action ηT z' = (if ja = m then u' else 0) + ⟨ci.chartContact m, hxM m⟩ * c := by
    intro m u' z' hz'
    obtain ⟨cu, hcu⟩ : ∃ c : ci.chartRing, (c : ci.AdjoinRadicalAway) = ci.actionLocal Dt T (u' : ci.AdjoinRadicalAway) := ⟨D1.action ηT u', hηT u'⟩
    refine ⟨-((ci.scaledWeight m : ℕ) : ci.chartRing) * L * u' + cu, Subtype.ext ?_⟩
    rw [hηT, hz', actionLocal_scaledField_mul_x' hext]
    have hY := hYx ja m
    by_cases hm : ja = m
    · subst hm
      simp only [if_true] at hY ⊢
      rw [hY, _root_.map_one, sub_self, neg_zero, BlowupChartTransforms.radicalZpow_zero]
      simp only [L]
      push_cast
      rw [hcu, hTdef]
      ring
    · simp only [hm, if_false] at hY ⊢
      rw [hY, _root_.map_zero]
      simp only [L]
      push_cast
      rw [hcu, hTdef]
      ring
  have hθ2z : D1.action θ2 z ∉ q1 := by
    intro hin
    have hsum : ∀ i, D1.action ηT (Z.get i) ∈ q1 := by
      intro i
      obtain ⟨m, hm, ham, u', hu', hz'⟩ := get_of_isTransformedContactSystem D1 q1 Z hG i
      obtain ⟨c, hc⟩ := hηux m u' (Z.get i) hz'
      have hne : ja ≠ m := by intro e; rw [← e] at hm; exact absurd hm (lt_irrefl _)
      rw [hc, if_neg hne, zero_add]
      apply Ideal.mul_mem_right
      apply hxq m u' (Z.get i) hu' hz'
      have hzC := get_mem_Cof D1 q1 h1a h1b hD1 hR1 Z hZc a hapos i
      rw [ham] at hzC
      exact hNT _ (by simp only [recipWithTop]; have := ha1 m; positivity) hzC
    obtain ⟨c, hc⟩ := hηux ja u z hzu'
    rw [if_pos rfl] at hc
    have e : D1.action θ2 z = u0 * u + u0 * (⟨ci.chartContact ja, hxM ja⟩ * c) -
        ∑ i, D1.action ηT (Z.get i) * D1.action (Y i) z := by
      rw [hθ2, act_sub_left, act_smul_left, act_sum_left, hc]
      simp only [act_smul_left]
      ring
    rw [e] at hin
    have h3 : u0 * (⟨ci.chartContact ja, hxM ja⟩ * c) - ∑ i, D1.action ηT (Z.get i) * D1.action (Y i) z ∈ q1 :=
      Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hxjq))
        (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_right _ _ (hsum i)))
    have h4 : u0 * u ∈ q1 := by
      have := Ideal.sub_mem _ hin h3
      simpa [add_sub_assoc] using this
    exact (hq1.mem_or_mem h4).elim hu0 hu

  have haN1 : D1.nextStageInvariant q1 Z = a := by
    refine le_antisymm ?_ hge'
    by_contra hgt
    rw [not_le] at hgt
    have hposN : (0 : WithTop ℚ) < D1.nextStageInvariant q1 Z := lt_trans hapos hgt
    have hNT' : FiltrationNontrivialAt q1 (D1.stageCoeffRees q1 Z (D1.nextStageInvariant q1 Z)) :=
      ((h1b D1 q1 hD1 hq1 hR1 Z hZc).2.2.1 _ hposN).mpr le_rfl
    have hA' := h1a D1 q1 hD1 hq1 hR1 Z hZc _ hposN
    have hz' : z ∈ D1.stageCoeffRees q1 Z (D1.nextStageInvariant q1 Z) (recipWithTop a) := hA.2.1 _ hgt.le _ hz
    have hdz := hA'.1.2.2.1 θ2 hθ2G _ z hz'
    have hlt : recipWithTop (D1.nextStageInvariant q1 Z) < recipWithTop a := by
      revert hgt
      cases hN : D1.nextStageInvariant q1 Z with
      | top => intro _; simpa [recipWithTop] using hrpos
      | coe b =>
        intro hgt
        have hab : ci.invariant ja < b := by rw [hadef] at hgt; exact_mod_cast hgt
        simp only [recipWithTop, hrec]
        exact one_div_lt_one_div_of_lt (lt_of_lt_of_le one_pos ha1') hab
    exact hθ2z (hNT' _ (by linarith) hdz)
  refine ⟨z, ⟨hZc, by rw [haN1]; exact WithTop.coe_ne_top, by rw [haN1]; exact hz, θ2, hθ2G, hθ2z⟩,
    ⟨hG, hlen, by rw [haN1], u, hu, hzu'⟩, ?_⟩
  intro pr hpr
  have hpr' : pr ∈ Δ.coeffGens (Δ.fieldsVanishingOn (ContactStages.contactsUpTo ci j)) (Δ.stageGens q (ContactStages.contactsUpTo ci j)) (recipWithTop a) := by
    rw [← hSsucc]; exact hpr
  obtain ⟨n, hn, hNL⟩ := hgens pr hpr'
  refine ⟨n, hn, ?_⟩
  show TransformNear.MemNear ci q1 (D1.stageCoeffRees q1 Z (D1.nextStageInvariant q1 Z) pr.2) _
  rw [haN1]
  exact hNL

end InvariantDrop

end Foliation.AllRanks.Resolution

end
