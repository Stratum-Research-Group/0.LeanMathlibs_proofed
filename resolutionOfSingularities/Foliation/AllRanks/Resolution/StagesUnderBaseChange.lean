import Foliation.AllRanks.Resolution.StagesAlongRingMaps

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.StageComparison

open Resolution

variable {M M' : Type u} [CommRing M] [CommRing M']

lemma act_piSingle_one (Δ : DerivationDatum M) (k : Fin Δ.rank) (f : M) : Δ.action (Pi.single k 1) f = Δ.derivation k f := by
  simp [DerivationDatum.action, Pi.single_apply]

section bc
variable (Δ : DerivationDatum M) (σ : M →+* M') (D' : Fin Δ.rank → IntDerivation M')

lemma act_baseChange_map (hc : Δ.CompatibleDerivations σ D') (θ : Fin Δ.rank → M) (z : M) :
    (Δ.baseChange σ D').action (fun i => σ (θ i)) (σ z) = σ (Δ.action θ z) := by
  have hc' : ∀ i f, D' i (σ f) = σ (Δ.derivation i f) := hc
  show ∑ i : Fin Δ.rank, σ (θ i) * D' i (σ z) = σ (∑ i, θ i * Δ.derivation i z)
  simp only [hc', map_sum, map_mul]

lemma baseChange_maps_g (hc : Δ.CompatibleDerivations σ D') (xs : List M) :
    ∀ θ ∈ Δ.fieldsVanishingOn xs, ∃ θ' ∈ (Δ.baseChange σ D').fieldsVanishingOn (xs.map σ),
      ∀ z, (Δ.baseChange σ D').action θ' (σ z) = σ (Δ.action θ z) := by
  intro θ hθ
  refine ⟨fun i => σ (θ i), ?_, act_baseChange_map Δ σ D' hc θ⟩
  intro x' hx'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
  rw [act_baseChange_map Δ σ D' hc, hθ x hx, map_zero]

lemma baseChange_lifts_g (hD : Δ.IsLieDatum) (hc : Δ.CompatibleDerivations σ D') (q : Ideal M) [hq : q.IsPrime] (hR : Δ.ideal ≤ q)
    (q' : Ideal M') (hqq : q'.comap σ = q) (xs : List M) (hcs : Δ.IsContactSystem q xs) :
    ∀ θ' ∈ (Δ.baseChange σ D').fieldsVanishingOn (xs.map σ), ∃ w ∉ q', ∃ n : ℕ, ∃ c : Fin n → M',
      ∃ ζ : Fin n → Fin Δ.rank → M, (∀ i, ζ i ∈ Δ.fieldsVanishingOn xs) ∧
        ∀ z, w * (Δ.baseChange σ D').action θ' (σ z) = ∑ i, c i * σ (Δ.action (ζ i) z) := by
  intro θ' hθ'
  have hc' : ∀ i f, D' i (σ f) = σ (Δ.derivation i f) := hc
  obtain ⟨-, u, hu, Y, hY⟩ := (ContactStages.contactsLeRankAndRunExists Δ q hD hq hR).1 xs hcs
  let ζ : Fin Δ.rank → Fin Δ.rank → M := fun k => u • Pi.single k 1 - ∑ l, Δ.derivation k (xs.get l) • Y l
  have hζ : ∀ k z, Δ.action (ζ k) z = u * Δ.derivation k z - ∑ l, Δ.derivation k (xs.get l) * Δ.action (Y l) z := by
    intro k z
    simp only [ζ, act_sub_left, act_smul_left, act_sum_left, act_piSingle_one]
  refine ⟨σ u, fun h => hu (by rw [← hqq]; exact Ideal.mem_comap.mpr h), Δ.rank, θ', ζ, ?_, ?_⟩
  · intro k x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    rw [hζ]
    simp only [hY, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · intro z
    have key : ∀ l, ∑ k : Fin Δ.rank, θ' k * σ (Δ.derivation k (xs.get l)) = 0 := by
      intro l
      have h0 := hθ' _ (List.mem_map.mpr ⟨_, List.get_mem xs l, rfl⟩)
      have h0' : ∑ k : Fin Δ.rank, θ' k * D' k (σ (xs.get l)) = 0 := h0
      simpa only [hc'] using h0'
    have e1 : ∑ k : Fin Δ.rank, θ' k * σ (Δ.action (ζ k) z) = σ u * ∑ k : Fin Δ.rank, θ' k * σ (Δ.derivation k z) -
        ∑ l, (∑ k : Fin Δ.rank, θ' k * σ (Δ.derivation k (xs.get l))) * σ (Δ.action (Y l) z) := by
      simp only [hζ, map_sub, map_mul, map_sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ l, (∑ k : Fin Δ.rank, θ' k * σ (Δ.derivation k (xs.get l))) * σ (Δ.action (Y l) z) = 0 := by
      simp only [key, zero_mul, Finset.sum_const_zero]
    rw [e1, e2, sub_zero]
    show σ u * ∑ k : Fin Δ.rank, θ' k * D' k (σ z) = _
    simp only [hc']

theorem baseChange_isContactSystem_invariantList_and_correspondence (hD : Δ.IsLieDatum) (hc : Δ.CompatibleDerivations σ D') (q : Ideal M) [hq : q.IsPrime]
    (hR : Δ.ideal ≤ q) (q' : Ideal M') [hq' : q'.IsPrime] (hqq : q'.comap σ = q) :
    ∀ xs : List M, Δ.IsContactSystem q xs →
      (Δ.baseChange σ D').IsContactSystem q' (xs.map σ) ∧
      (Δ.baseChange σ D').invariantList q' (xs.map σ) = Δ.invariantList q xs ∧
      StageCorrespondence Δ (Δ.baseChange σ D') σ q' (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs)
        ((Δ.baseChange σ D').fieldsVanishingOn (xs.map σ)) ((Δ.baseChange σ D').stageGens q' (xs.map σ)) := by
  intro xs
  induction xs with
  | nil =>
    intro hcs
    refine ⟨trivial, rfl, baseChange_maps_g Δ σ D' hc [], baseChange_lifts_g Δ σ D' hD hc q hR q' hqq [] hcs, ?_, ?_⟩
    · rintro p ⟨hp1, hp2⟩
      show σ p.1 ∈ Δ.ideal.map σ ∧ p.2 = 1
      exact ⟨Ideal.mem_map_of_mem σ hp1, hp2⟩
    · rintro p ⟨hp1, hp2⟩
      rw [hp2]
      refine memNear_of_mem (Ideal.map_mono ?_ hp1)
      intro g hg
      exact fst_mem_rees_of_mem_gens (Δ.stageGens q []) (p := (g, 1)) ⟨hg, rfl⟩ le_rfl
  | cons x xs ih =>
    intro hcs
    obtain ⟨hcs0, hne, hxC, θ, hθ, hθx⟩ := hcs
    obtain ⟨ihc, ihl, ihC⟩ := ih hcs0
    have haN : (Δ.baseChange σ D').nextStageInvariant q' (xs.map σ) = Δ.nextStageInvariant q xs :=
      nextInvariant_eq_nextInvariant ihC hqq (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q xs).1 (ContactStages.positiveDegreeGens_and_finite_degrees_S _ q' _).1 (ContactStages.orderRatios_eq_empty_or_exists_isLeast_at_stage Δ q xs)
    have hι : 0 ≤ recipWithTop (Δ.nextStageInvariant q xs) := ContactStages.recipWithTop_nonneg (ContactStages.nextStageInvariant_nonneg Δ q xs)
    obtain ⟨hn1, hn2⟩ := coeffGens_maps_and_memNear_map ihC (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q xs).1 hι
    have hcs' : Δ.IsContactSystem q (x :: xs) := ⟨hcs0, hne, hxC, θ, hθ, hθx⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, DerivationDatum.IsContactSystem]
      refine ⟨ihc, by rw [haN]; exact hne, ?_, ?_⟩
      · show σ x ∈ reesOfGens ((Δ.baseChange σ D').coeffGens _ _
          (recipWithTop ((Δ.baseChange σ D').nextStageInvariant q' (xs.map σ)))) (recipWithTop ((Δ.baseChange σ D').nextStageInvariant q' (xs.map σ)))
        rw [haN]
        exact map_rees_le_rees σ hn1 _ (Ideal.mem_map_of_mem σ hxC)
      · obtain ⟨θ', hθ', h⟩ := baseChange_maps_g Δ σ D' hc xs θ hθ
        exact ⟨θ', hθ', by rw [h]; intro h'; exact hθx (by rw [← hqq]; exact Ideal.mem_comap.mpr h')⟩
    · show (Δ.baseChange σ D').invariantList q' (xs.map σ) ++ [untopOrZero ((Δ.baseChange σ D').nextStageInvariant q' (xs.map σ))] =
        Δ.invariantList q xs ++ [untopOrZero (Δ.nextStageInvariant q xs)]
      rw [ihl, haN]
    · refine ⟨baseChange_maps_g Δ σ D' hc _, baseChange_lifts_g Δ σ D' hD hc q hR q' hqq _ hcs', ?_, ?_⟩
      · show ∀ p ∈ Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs)),
          (σ p.1, p.2) ∈ (Δ.baseChange σ D').coeffGens _ _ (recipWithTop ((Δ.baseChange σ D').nextStageInvariant q' (xs.map σ)))
        rw [haN]; exact hn1
      · show ∀ p ∈ (Δ.baseChange σ D').coeffGens _ _ (recipWithTop ((Δ.baseChange σ D').nextStageInvariant q' (xs.map σ))),
          MemNear q' ((reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop (Δ.nextStageInvariant q xs))) p.2).map σ) p.1
        rw [haN]; exact hn2

theorem isCompleteContactSystem_baseChange (hD : Δ.IsLieDatum) (hc : Δ.CompatibleDerivations σ D') (q : Ideal M) [hq : q.IsPrime]
    (hR : Δ.ideal ≤ q) (q' : Ideal M') [hq' : q'.IsPrime] (hqq : q'.comap σ = q) (xs : List M)
    (h : Δ.IsCompleteContactSystem q xs) :
    (Δ.baseChange σ D').IsCompleteContactSystem q' (xs.map σ) ∧
    (Δ.baseChange σ D').invariantList q' (xs.map σ) = Δ.invariantList q xs ∧
    FiltrationEqAt q' ((Δ.baseChange σ D').terminalRees q' (xs.map σ)) (fun e => (Δ.terminalRees q xs e).map σ) := by
  obtain ⟨hc1, hl, hC⟩ := baseChange_isContactSystem_invariantList_and_correspondence Δ σ D' hD hc q hR q' hqq xs h.1
  have haN : (Δ.baseChange σ D').nextStageInvariant q' (xs.map σ) = Δ.nextStageInvariant q xs :=
    nextInvariant_eq_nextInvariant hC hqq (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q xs).1 (ContactStages.positiveDegreeGens_and_finite_degrees_S _ q' _).1 (ContactStages.orderRatios_eq_empty_or_exists_isLeast_at_stage Δ q xs)
  obtain ⟨hn1, hn2⟩ := coeffGens_maps_and_memNear_map hC (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q xs).1 (le_refl (0 : ℚ))
  exact ⟨⟨hc1, by rw [haN]; exact h.2⟩, hl, filtrationEqAt_rees_map hn1 hn2⟩

end bc

end Foliation.AllRanks.Resolution.StageComparison

namespace Foliation.AllRanks.Resolution

open Resolution StageComparison

theorem StageComparison.invariantBaseChange : AnyUniverse.InvariantBaseChange.{u} := by
  intro M M' _ _ Δ σ D' q q' hD hD' hc hq hR hq' hqq
  have := hq
  have := hq'
  have hR' : (Δ.baseChange σ D').ideal ≤ q' := by
    show Δ.ideal.map σ ≤ q'
    rw [Ideal.map_le_iff_le_comap, hqq]; exact hR
  obtain ⟨xs0, hrun0, -⟩ := (ContactStages.contactsLeRankAndRunExists Δ q hD hq hR).2
  have h0 := isCompleteContactSystem_baseChange Δ σ D' hD hc q hR q' hqq xs0 hrun0
  have h2 := (ContactIndependence.invariantIndependentOfContacts Δ q hD hq hR).2 xs0 hrun0
  have h2' := (ContactIndependence.invariantIndependentOfContacts (Δ.baseChange σ D') q' hD' hq' hR').2 _ h0.1
  refine ⟨fun xs h => ⟨(isCompleteContactSystem_baseChange Δ σ D' hD hc q hR q' hqq xs h).1,
    (isCompleteContactSystem_baseChange Δ σ D' hD hc q hR q' hqq xs h).2.1⟩, ?_, ?_⟩
  · rw [h2'.1, h0.2.1, h2.1]
  · exact filtrationEqAt_trans h2'.2 (filtrationEqAt_trans h0.2.2 (filtrationEqAt_map σ hqq (filtrationEqAt_symm h2.2)))

end Foliation.AllRanks.Resolution
