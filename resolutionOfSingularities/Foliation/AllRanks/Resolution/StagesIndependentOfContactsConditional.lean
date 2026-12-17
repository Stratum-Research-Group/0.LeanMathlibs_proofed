import Foliation.AllRanks.Resolution.StabilityTransferBetweenContacts

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactIndependence

open Resolution

section main
variable {M : Type u} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime]

lemma saturationFamily_cof_le_of_same_orders (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NonTrivStagesAndOrderGrowth.{u}) (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) (xs xs' : List M)
    (hc : Δ.IsContactSystem q xs) (hc' : Δ.IsContactSystem q xs') (hlen : xs.length = xs'.length)
    (hA : ∀ k, Δ.stageInvariant q (xs.drop k) = Δ.stageInvariant q (xs'.drop k))
    (hC : saturationFamily q (Δ.stageRees q xs) = saturationFamily q (Δ.stageRees q xs')) (a : WithTop ℚ) (ha : Δ.stageInvariant q xs ≤ a) (e : ℚ) :
    saturationFamily q (Δ.stageCoeffRees q xs a) e ≤ saturationFamily q (Δ.stageCoeffRees q xs' a) e := by
  obtain ⟨r, hr, har⟩ := exists_rat_one_le_eq_a Δ q h1b hD hR hc'
  have ha' : Δ.stageInvariant q xs' ≤ a := by
    have h0 := hA 0; simp only [List.drop_zero] at h0; rw [← h0]; exact ha
  have ha0 : 0 < a := by
    rw [har] at ha'
    exact lt_of_lt_of_le (by exact_mod_cast (show (0:ℚ) < r by linarith)) ha'
  have hrecip : 0 ≤ recipWithTop a := recipWithTop_nonneg a ha0.le
  have hK : IsReesFiltration (saturationFamily q (Δ.stageCoeffRees q xs' a)) := isReesFiltration_saturationFamily q (isReesFiltration_rees _)
  have hsat : ∀ e (u y : M), u ∉ q → u * y ∈ saturationFamily q (Δ.stageCoeffRees q xs' a) e →
      y ∈ saturationFamily q (Δ.stageCoeffRees q xs' a) e := fun e u y hu h => mem_saturationFamily_of_mul q _ hu h
  have hCK : ∀ e, Δ.stageRees q xs e ≤ saturationFamily q (Δ.stageCoeffRees q xs' a) e := by
    intro e y hy
    have h1 : y ∈ saturationFamily q (Δ.stageRees q xs') e := by rw [← hC]; exact le_saturationFamily q _ e hy
    exact saturation_mono q (c_le_cof Δ q xs' a e) h1
  have hstab : ∀ η ∈ Δ.fieldsVanishingOn xs, Δ.HasDegree (saturationFamily q (Δ.stageCoeffRees q xs' a)) η (recipWithTop a) := by
    refine hasDegree_of_stable_under_other_contacts Δ q h1b hD hR hK hsat xs'.length xs' xs hc' hc rfl hlen
      (fun k => (hA k).symm) ?_ ?_ (recipWithTop a) ?_ ?_
    · intro i hi
      rw [← hA i]
      exact hCK _ (c_drop_le Δ q i xs _ (isContactSystem_getElem Δ q hc hi).2.1)
    · intro i hi θ hθ
      obtain ⟨ri, hri, hai⟩ := exists_rat_one_le_eq_a Δ q h1b hD hR (isContactSystem_drop Δ q i xs' hc')
      have hnn : 0 ≤ recipWithTop (Δ.stageInvariant q (xs'.drop i)) := by
        rw [hai, recipWithTop_coe]; have : (0:ℚ) < ri := by linarith
        positivity
      exact hasDegree_saturationFamily_of_hasDegreeAt q Δ (isReesFiltration_rees _).2.1 hnn
        ((h1a Δ q hD hq hR xs' hc' a ha0).2.2 ha' i hi θ hθ)
    · rw [har]
      rw [har] at ha'
      induction a using WithTop.recTopCoe with
      | top => rw [recipWithTop_coe]; show (0:ℚ) ≤ 1 / r; positivity
      | coe s => exact recipWithTop_le_recipWithTop_of_le hr ha'
    · intro θ hθ
      exact hasDegree_saturationFamily_of_hasDegree q Δ (isReesFiltration_rees _).2.1 hrecip (hasDegree_rees_coeffGens Δ hrecip θ hθ)
  have hle : ∀ e, Δ.stageCoeffRees q xs a e ≤ saturationFamily q (Δ.stageCoeffRees q xs' a) e :=
    rees_coeffGens_le_of_gens_mem Δ hK (fun p hp => hCK p.2 (mem_rees_of_mem hp)) hstab
  rintro y ⟨u, hu, hy⟩
  exact hsat e u y hu (hle e hy)

theorem stages_eq_of_isContactSystem_of_length_eq (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NonTrivStagesAndOrderGrowth.{u}) (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) :
    ∀ (n : ℕ) (xs xs' : List M), Δ.IsContactSystem q xs → Δ.IsContactSystem q xs' → xs.length = n →
    xs'.length = n →
    (∀ k, Δ.stageInvariant q (xs.drop k) = Δ.stageInvariant q (xs'.drop k)) ∧ Δ.invariantList q xs = Δ.invariantList q xs' ∧
    saturationFamily q (Δ.stageRees q xs) = saturationFamily q (Δ.stageRees q xs') ∧ Δ.nextStageInvariant q xs = Δ.nextStageInvariant q xs' ∧
    ∀ a : WithTop ℚ, Δ.stageInvariant q xs ≤ a → saturationFamily q (Δ.stageCoeffRees q xs a) = saturationFamily q (Δ.stageCoeffRees q xs' a) := by
  intro n
  induction n with
  | zero =>
    intro xs xs' _ _ hl hl'
    have h1 : xs = [] := List.eq_nil_of_length_eq_zero hl
    have h2 : xs' = [] := List.eq_nil_of_length_eq_zero hl'
    subst h1; subst h2
    exact ⟨fun _ => rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro xs xs' hc hc' hl hl'
    obtain _ | ⟨x, ys⟩ := xs
    · simp at hl
    obtain _ | ⟨x', ys'⟩ := xs'
    · simp at hl'
    obtain ⟨hA, hL, hC, hN, hCof⟩ :=
      ih ys ys' hc.1 hc'.1 (by simpa using hl) (by simpa using hl')
    have hA' : ∀ k, Δ.stageInvariant q ((x :: ys).drop k) = Δ.stageInvariant q ((x' :: ys').drop k) := by
      intro k
      cases k with
      | zero => simpa [a_cons_eq_nextStageInvariant] using hN
      | succ k => simpa using hA k
    have hC' : saturationFamily q (Δ.stageRees q (x :: ys)) = saturationFamily q (Δ.stageRees q (x' :: ys')) := by
      rw [c_cons_eq_cof, c_cons_eq_cof, ← hN]
      exact hCof _ ((le_max_left _ _).trans (h1b Δ q hD hq hR ys hc.1).2)
    have hlen : (x :: ys).length = (x' :: ys').length := by rw [hl, hl']
    have hCof' : ∀ a : WithTop ℚ, Δ.stageInvariant q (x :: ys) ≤ a →
        saturationFamily q (Δ.stageCoeffRees q (x :: ys) a) = saturationFamily q (Δ.stageCoeffRees q (x' :: ys') a) := by
      intro a ha
      have ha' : Δ.stageInvariant q (x' :: ys') ≤ a := by
        have h0 := hA' 0; simp only [List.drop_zero] at h0; rw [← h0]; exact ha
      funext e
      exact le_antisymm (saturationFamily_cof_le_of_same_orders Δ q h1a h1b hD hR _ _ hc hc' hlen hA' hC' a ha e)
        (saturationFamily_cof_le_of_same_orders Δ q h1a h1b hD hR _ _ hc' hc hlen.symm (fun k => (hA' k).symm) hC'.symm a ha' e)
    have key : ∀ a : WithTop ℚ, 1 ≤ a → Δ.stageInvariant q (x :: ys) ≤ a →
        (a ≤ Δ.nextStageInvariant q (x :: ys) ↔ a ≤ Δ.nextStageInvariant q (x' :: ys')) := by
      intro a h1 ha
      have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one h1
      have e1 := (h1b Δ q hD hq hR _ hc).1 a ha0
      have e2 := (h1b Δ q hD hq hR _ hc').1 a ha0
      have e3 : FiltrationNontrivialAt q (Δ.stageCoeffRees q (x :: ys) a) ↔ FiltrationNontrivialAt q (Δ.stageCoeffRees q (x' :: ys') a) := by
        rw [← filtrationNontrivialAt_saturationFamily_iff q, hCof' a ha, filtrationNontrivialAt_saturationFamily_iff q]
      exact e1.symm.trans (e3.trans e2)
    have m1 := (h1b Δ q hD hq hR _ hc).2
    have m2 := (h1b Δ q hD hq hR _ hc').2
    have hN' : Δ.nextStageInvariant q (x :: ys) = Δ.nextStageInvariant q (x' :: ys') := by
      apply le_antisymm
      · exact (key _ ((le_max_right _ _).trans m1) ((le_max_left _ _).trans m1)).mp le_rfl
      · have hh : Δ.stageInvariant q (x :: ys) ≤ Δ.nextStageInvariant q (x' :: ys') := by
          rw [show Δ.stageInvariant q (x :: ys) = Δ.stageInvariant q (x' :: ys') by simpa using hA' 0]
          exact (le_max_left _ _).trans m2
        exact (key _ ((le_max_right _ _).trans m2) hh).mpr le_rfl
    refine ⟨hA', ?_, hC', hN', hCof'⟩
    show Δ.invariantList q ys ++ [untopOrZero (Δ.nextStageInvariant q ys)] = Δ.invariantList q ys' ++ [untopOrZero (Δ.nextStageInvariant q ys')]
    rw [hL, hN]

lemma false_of_isCompleteContactSystem_length_lt (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NonTrivStagesAndOrderGrowth.{u}) (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) {xs ys : List M}
    (hx : Δ.IsCompleteContactSystem q xs) (hy : Δ.IsCompleteContactSystem q ys) (hlt : ys.length < xs.length) : False := by
  have hk : xs.length - ys.length - 1 < xs.length := by omega
  have hc := isContactSystem_drop Δ q (xs.length - ys.length - 1) xs hx.1
  rw [List.drop_eq_getElem_cons hk] at hc
  have hd : (xs.drop (xs.length - ys.length - 1 + 1)).length = ys.length := by simp; omega
  obtain ⟨-, -, -, hN, -⟩ := stages_eq_of_isContactSystem_of_length_eq Δ q h1a h1b hD hR _ _ ys hc.1 hy.1 hd rfl
  exact hc.2.1 (hN.trans hy.2)

end main

theorem invariantIndependentOfContacts_of_reesClosureIsLeastStable_of_nonTrivStagesAndOrderGrowth (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NonTrivStagesAndOrderGrowth.{u}) : AnyUniverse.InvariantIndependentOfContacts.{u} := by
  intro M _ Δ q hD hq hR
  refine ⟨fun xs xs' hc hc' hl => ?_, fun xs hrun => ?_⟩
  · obtain ⟨-, hL, hC, hN, hCof⟩ := stages_eq_of_isContactSystem_of_length_eq Δ q h1a h1b hD hR _ xs xs' hc hc' rfl hl.symm
    exact ⟨hL, (filtrationEqAt_iff_saturationFamily_eq q).mpr hC, hN, fun a ha => (filtrationEqAt_iff_saturationFamily_eq q).mpr (hCof a ha)⟩
  · have h : ∃ xs, Δ.IsCompleteContactSystem q xs := ⟨xs, hrun⟩
    have hs := Classical.choose_spec h
    have hlen : (Classical.choose h).length = xs.length := by
      rcases lt_trichotomy (Classical.choose h).length xs.length with hlt | heq | hgt
      · exact (false_of_isCompleteContactSystem_length_lt Δ q h1a h1b hD hR hrun hs hlt).elim
      · exact heq
      · exact (false_of_isCompleteContactSystem_length_lt Δ q h1a h1b hD hR hs hrun hgt).elim
    obtain ⟨-, hL, -, -, hCof⟩ :=
      stages_eq_of_isContactSystem_of_length_eq Δ q h1a h1b hD hR _ (Classical.choose h) xs hs.1 hrun.1 rfl hlen.symm
    refine ⟨?_, ?_⟩
    · rw [DerivationDatum.invariantAt, dif_pos h]; exact hL
    · rw [DerivationDatum.terminalReesAt, dif_pos h]; exact (filtrationEqAt_iff_saturationFamily_eq q).mpr (hCof ⊤ le_top)

theorem invariantIndependentOfContacts_of_reesClosureIsLeastStable_of_nextOrderAndContactExist (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) (h1b : NextOrderAndContactExist'.{u}) : AnyUniverse.InvariantIndependentOfContacts.{u} :=
  invariantIndependentOfContacts_of_reesClosureIsLeastStable_of_nonTrivStagesAndOrderGrowth h1a (nonTrivStagesAndOrderGrowth_of_nextOrderAndContactExist h1b)

end Foliation.AllRanks.Resolution.ContactIndependence
