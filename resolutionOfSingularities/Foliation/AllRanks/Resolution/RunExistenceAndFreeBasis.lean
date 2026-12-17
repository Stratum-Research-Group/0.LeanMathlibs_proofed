import Foliation.AllRanks.Resolution.StabilityAlongContacts

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Resolution Finset ContactStages

theorem ContactStages.nextOrderAndContactExist : NextOrderAndContactExist'.{u} := by
  intro M _ Δ q hD hq hR xs hc
  have := hq
  have g := condIIAndOrderGrowth_drop_of_isContactSystem Δ q hD hR xs hc
  have g0 := g 0
  rw [List.drop_zero] at g0
  obtain ⟨h6, h7⟩ := nontrivialStableAt_and_stableAt_cof_nextStageInvariant Δ q hD xs hc g
  exact ⟨orderRatios_eq_empty_or_exists_isLeast_at_stage Δ q xs, g0.1, fun a ha => filtrationNontrivialAt_cof_iff_le_nextStageInvariant Δ q xs ha, g0.2,
    fun hne => exists_isContactSystem_cons_of_nextStageInvariant_ne_top Δ q xs hc (le_trans (le_max_right _ _) g0.2) hne, h6, h7⟩

lemma ContactStages.exists_isCompleteContactSystem_of_isContactSystem {M : Type*} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M) [q.IsPrime]
    (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) :
    ∀ n : ℕ, ∀ xs : List M, Δ.IsContactSystem q xs → Δ.rank - xs.length ≤ n → ∃ ys, Δ.IsCompleteContactSystem q ys := by
  intro n
  induction n with
  | zero =>
    intro xs hc hn
    by_cases htop : Δ.nextStageInvariant q xs = ⊤
    · exact ⟨xs, hc, htop⟩
    · have g0 := condIIAndOrderGrowth_drop_of_isContactSystem Δ q hD hR xs hc 0
      rw [List.drop_zero] at g0
      obtain ⟨x, hx⟩ := exists_isContactSystem_cons_of_nextStageInvariant_ne_top Δ q xs hc (le_trans (le_max_right _ _) g0.2) htop
      have := (hasAdaptedBasis_of_isContactSystem Δ q _ hx).1
      simp only [List.length_cons] at this
      omega
  | succ n ih =>
    intro xs hc hn
    by_cases htop : Δ.nextStageInvariant q xs = ⊤
    · exact ⟨xs, hc, htop⟩
    · have g0 := condIIAndOrderGrowth_drop_of_isContactSystem Δ q hD hR xs hc 0
      rw [List.drop_zero] at g0
      obtain ⟨x, hx⟩ := exists_isContactSystem_cons_of_nextStageInvariant_ne_top Δ q xs hc (le_trans (le_max_right _ _) g0.2) htop
      have := (hasAdaptedBasis_of_isContactSystem Δ q _ hx).1
      simp only [List.length_cons] at this
      exact ih (x :: xs) hx (by simp only [List.length_cons]; omega)

theorem ContactStages.contactsLeRankAndRunExists : AnyUniverse.ContactsLeRankAndRunExists.{u} := by
  intro M _ Δ q hD hq hR
  have := hq
  refine ⟨fun xs hc => ?_, ?_⟩
  · obtain ⟨hlen, u, hu, Y, -, -, -, hY, -⟩ := hasAdaptedBasis_of_isContactSystem Δ q xs hc
    exact ⟨hlen, u, hu, Y, hY⟩
  · obtain ⟨ys, hys⟩ := exists_isCompleteContactSystem_of_isContactSystem Δ q hD hR Δ.rank [] trivial (by simp)
    exact ⟨ys, hys, (hasAdaptedBasis_of_isContactSystem Δ q ys hys.1).1⟩

theorem ContactStages.freeBasisAdaptedToContacts : AnyUniverse.FreeBasisAdaptedToContacts.{u} := by
  intro M _ Δ q hD hq hR xs hc
  have := hq
  obtain ⟨hlen, u, hu, Y, T, hcard, β, hY, hβG, hspan, hgen, hind⟩ := hasAdaptedBasis_of_isContactSystem Δ q xs hc
  let e : Fin (Δ.rank - xs.length) ≃ T := (finCongr hcard.symm).trans T.equivFin.symm
  have hsumT : ∀ f : Fin Δ.rank → Fin Δ.rank → M, ∑ s, f (e s).1 = ∑ t ∈ T, f t := fun f => by
    rw [Equiv.sum_comp e (fun t : T => f t.1), Finset.sum_coe_sort T f]
  refine ⟨u, hu, Y, fun s => β (e s).1, hY, fun s => hβG _ (e s).2, ?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨n, c, hc'⟩ := hspan η hη
    exact ⟨n, fun s => c (e s).1, by rw [hc', ← hsumT (fun t => c t • β t)]⟩
  · intro η
    obtain ⟨n, c, d, hcd⟩ := hgen η
    exact ⟨n, c, fun s => d (e s).1, by rw [hcd, ← hsumT (fun t => d t • β t)]⟩
  · intro c d h0
    let d' : Fin Δ.rank → M := fun t => if ht : t ∈ T then d (e.symm ⟨t, ht⟩) else 0
    have hd' : ∀ s, d' (e s).1 = d s := fun s => by simp [d', (e s).2]
    have hsum : ∑ l, c l • Y l + ∑ t ∈ T, d' t • β t = 0 := by
      rw [← hsumT (fun t => d' t • β t)]
      simp only [hd']
      exact h0
    obtain ⟨n, hcn, hdn⟩ := hind c d' hsum
    exact ⟨n, hcn, fun s => by rw [← hd' s]; exact hdn _ (e s).2⟩

end Foliation.AllRanks.Resolution
