import Foliation.AllRanks.Resolution.StagesAlongRingMaps
import Foliation.AllRanks.Resolution.ReesFamiliesAndDerivationDegree

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.StageComparison

open Resolution

variable {M M' : Type u} [CommRing M] [CommRing M']

lemma recipWithTop_one : recipWithTop (1 : WithTop ℚ) = 1 := by
  show recipWithTop ((1 : ℚ) : WithTop ℚ) = 1
  simp [recipWithTop]

lemma exists_isCompleteContactSystem_append (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime] (hD : Δ.IsLieDatum) (hR : Δ.ideal ≤ q) :
    ∀ n : ℕ, ∀ zs : List M, Δ.IsContactSystem q zs → Δ.rank - zs.length ≤ n →
      ∃ ws, Δ.IsCompleteContactSystem q (ws ++ zs) := by
  intro n
  induction n with
  | zero =>
    intro zs hc hn
    by_cases htop : Δ.nextStageInvariant q zs = ⊤
    · exact ⟨[], hc, htop⟩
    · obtain ⟨z, hz⟩ := (ContactStages.nextOrderAndContactExist Δ q hD hq hR zs hc).2.2.2.2.1 htop
      have := ((ContactStages.contactsLeRankAndRunExists Δ q hD hq hR).1 _ hz).1
      simp only [List.length_cons] at this
      omega
  | succ n ih =>
    intro zs hc hn
    by_cases htop : Δ.nextStageInvariant q zs = ⊤
    · exact ⟨[], hc, htop⟩
    · obtain ⟨z, hz⟩ := (ContactStages.nextOrderAndContactExist Δ q hD hq hR zs hc).2.2.2.2.1 htop
      have := ((ContactStages.contactsLeRankAndRunExists Δ q hD hq hR).1 _ hz).1
      simp only [List.length_cons] at this
      obtain ⟨ws, hws⟩ := ih (z :: zs) hz (by simp only [List.length_cons]; omega)
      refine ⟨ws ++ [z], ?_⟩
      rw [List.append_assoc]
      exact hws

section res
variable (Δ : DerivationDatum M) (x : M) (Y : Fin Δ.rank → M) (Δ' : DerivationDatum M') (π : M →+* M')
  (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M'))

lemma mem_g_singleton_of_mem_g_append {ys : List M} {θ : Fin Δ.rank → M} (h : θ ∈ Δ.fieldsVanishingOn (ys ++ [x])) : θ ∈ Δ.fieldsVanishingOn [x] := by
  intro y hy
  rw [List.mem_singleton] at hy
  rw [hy]
  exact h x (List.mem_append_right _ (List.mem_singleton_self x))

lemma restriction_maps_g (hres : IsRestrictionDatum Δ x Y Δ' π ρ) (ys : List M) :
    ∀ θ ∈ Δ.fieldsVanishingOn (ys ++ [x]), ∃ θ' ∈ Δ'.fieldsVanishingOn (ys.map π),
      ∀ z, Δ'.action θ' (π z) = π (Δ.action θ z) := by
  obtain ⟨-, -, -, -, -, -, -, hρact, -, -⟩ := hres
  intro θ hθ
  have hθx := mem_g_singleton_of_mem_g_append Δ x hθ
  refine ⟨ρ θ, ?_, hρact θ hθx⟩
  intro x' hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
  rw [hρact θ hθx, hθ y (List.mem_append_left _ hy), map_zero]

lemma restriction_lifts_g (hD : Δ.IsLieDatum) (hres : IsRestrictionDatum Δ x Y Δ' π ρ) (q : Ideal M) [hq : q.IsPrime]
    (hR : Δ.ideal ≤ q) (q' : Ideal M') (hqq : q'.comap π = q) (ys : List M)
    (hcs : Δ.IsContactSystem q (ys ++ [x])) :
    ∀ θ' ∈ Δ'.fieldsVanishingOn (ys.map π), ∃ w ∉ q', ∃ n : ℕ, ∃ c : Fin n → M',
      ∃ ζ : Fin n → Fin Δ.rank → M, (∀ i, ζ i ∈ Δ.fieldsVanishingOn (ys ++ [x])) ∧
        ∀ z, w * Δ'.action θ' (π z) = ∑ i, c i * π (Δ.action (ζ i) z) := by
  obtain ⟨-, -, -, hker, hρsurj, -, -, hρact, -, -⟩ := hres
  have hπx : π x = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self x
  intro θ' hθ'
  obtain ⟨η, hηx, rfl⟩ := hρsurj θ'
  obtain ⟨-, u, hu, Yl, hY⟩ := (ContactStages.contactsLeRankAndRunExists Δ q hD hq hR).1 _ hcs
  have hz0 : ∀ l, π (Δ.action η ((ys ++ [x]).get l)) = 0 := by
    intro l
    rw [← hρact η hηx]
    have hm : (ys ++ [x]).get l ∈ ys ++ [x] := List.get_mem _ l
    rcases List.mem_append.mp hm with h | h
    · exact hθ' _ (List.mem_map.mpr ⟨_, h, rfl⟩)
    · rw [List.mem_singleton.mp h, hπx, act_zero_right]
  let η1 : Fin Δ.rank → M := u • η - ∑ l, Δ.action η ((ys ++ [x]).get l) • Yl l
  have hη1 : ∀ z, Δ.action η1 z = u * Δ.action η z -
      ∑ l, Δ.action η ((ys ++ [x]).get l) * Δ.action (Yl l) z := by
    intro z; simp only [η1, act_sub_left, act_smul_left, act_sum_left]
  refine ⟨π u, fun h => hu (by rw [← hqq]; exact Ideal.mem_comap.mpr h), 1, fun _ => 1,
    fun _ => η1, ?_, ?_⟩
  · intro _ y hy
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
    rw [hη1]
    simp only [hY, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · intro z
    simp only [Fin.sum_univ_one, one_mul, hη1, map_sub, map_mul, map_sum, hρact η hηx, hz0,
      zero_mul, Finset.sum_const_zero, sub_zero]

theorem restriction_isContactSystem_invariantList_and_correspondence (hD : Δ.IsLieDatum) (hres : IsRestrictionDatum Δ x Y Δ' π ρ) (q : Ideal M)
    [hq : q.IsPrime] (hR : Δ.ideal ≤ q) (q' : Ideal M') [hq' : q'.IsPrime] (hqq : q'.comap π = q)
    (haN : Δ.nextStageInvariant q [] = 1) :
    ∀ ys : List M, Δ.IsContactSystem q (ys ++ [x]) →
      Δ'.IsContactSystem q' (ys.map π) ∧ Δ.invariantList q (ys ++ [x]) = 1 :: Δ'.invariantList q' (ys.map π) ∧
      StageCorrespondence Δ Δ' π q' (Δ.fieldsVanishingOn (ys ++ [x])) (Δ.stageGens q (ys ++ [x])) (Δ'.fieldsVanishingOn (ys.map π))
        (Δ'.stageGens q' (ys.map π)) := by
  have hR' : Δ'.ideal = Δ.ideal.map π := hres.2.2.2.2.2.2.2.2.2
  intro ys
  induction ys with
  | nil =>
    intro hcs
    refine ⟨trivial, ?_, restriction_maps_g Δ x Y Δ' π ρ hres [],
      restriction_lifts_g Δ x Y Δ' π ρ hD hres q hR q' hqq [] hcs, ?_, ?_⟩
    · show Δ.invariantList q [] ++ [untopOrZero (Δ.nextStageInvariant q [])] = [1]
      rw [haN]; rfl
    · rintro p ⟨g, b, m, hgb, hy, hp2, hpos⟩
      have hg : g ∈ Δ.ideal := hgb.1
      have hb : b = 1 := hgb.2
      have hr : recipWithTop (Δ.nextInvariant (Δ.fieldsVanishingOn []) (Δ.stageGens q []) q) = 1 := by
        show recipWithTop (Δ.nextStageInvariant q []) = 1
        rw [haN, recipWithTop_one]
      rw [hr, hb] at hp2
      have hm : m = 0 := by
        rw [hp2] at hpos
        have h1 : (m : ℚ) < 1 := by linarith
        have h2 : m < 1 := by exact_mod_cast h1
        omega
      subst hm
      simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy
      show π p.1 ∈ Δ'.ideal ∧ p.2 = 1
      rw [hR', hy]
      exact ⟨Ideal.mem_map_of_mem π hg, by rw [hp2]; simp⟩
    · rintro p ⟨hp1, hp2⟩
      rw [hp2]
      have hp1' : p.1 ∈ Δ.ideal.map π := by rw [← hR']; exact hp1
      refine memNear_of_mem (Ideal.map_mono ?_ hp1')
      intro g hg
      refine fst_mem_rees_of_mem_gens (Δ.stageGens q [x]) (p := (g, 1)) ?_ le_rfl
      exact ContactStages.subset_coeffGens_of_positiveDegreeGens Δ (Δ.fieldsVanishingOn []) (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q []).1 _
        (show (g, (1 : ℚ)) ∈ Δ.stageGens q [] from ⟨hg, rfl⟩)
  | cons y ys ih =>
    intro hcs
    obtain ⟨hcs0, hne, hyC, θ, hθ, hθy⟩ := hcs
    obtain ⟨ihc, ihl, ihC⟩ := ih hcs0
    have haN' : Δ'.nextStageInvariant q' (ys.map π) = Δ.nextStageInvariant q (ys ++ [x]) :=
      nextInvariant_eq_nextInvariant ihC hqq (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q _).1 (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ' q' _).1 (ContactStages.orderRatios_eq_empty_or_exists_isLeast_at_stage Δ q _)
    have hι : 0 ≤ recipWithTop (Δ.nextStageInvariant q (ys ++ [x])) := ContactStages.recipWithTop_nonneg (ContactStages.nextStageInvariant_nonneg Δ q _)
    obtain ⟨hn1, hn2⟩ := coeffGens_maps_and_memNear_map ihC (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q _).1 hι
    have hcs' : Δ.IsContactSystem q ((y :: ys) ++ [x]) := ⟨hcs0, hne, hyC, θ, hθ, hθy⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, DerivationDatum.IsContactSystem]
      refine ⟨ihc, by rw [haN']; exact hne, ?_, ?_⟩
      · show π y ∈ reesOfGens (Δ'.coeffGens _ _ (recipWithTop (Δ'.nextStageInvariant q' (ys.map π)))) (recipWithTop (Δ'.nextStageInvariant q' (ys.map π)))
        rw [haN']
        exact map_rees_le_rees π hn1 _ (Ideal.mem_map_of_mem π hyC)
      · obtain ⟨θ', hθ', h⟩ := restriction_maps_g Δ x Y Δ' π ρ hres ys θ hθ
        exact ⟨θ', hθ', by rw [h]; intro h'; exact hθy (by rw [← hqq]; exact Ideal.mem_comap.mpr h')⟩
    · show Δ.invariantList q (ys ++ [x]) ++ [untopOrZero (Δ.nextStageInvariant q (ys ++ [x]))] =
        1 :: (Δ'.invariantList q' (ys.map π) ++ [untopOrZero (Δ'.nextStageInvariant q' (ys.map π))])
      rw [ihl, haN']; rfl
    · refine ⟨restriction_maps_g Δ x Y Δ' π ρ hres _, restriction_lifts_g Δ x Y Δ' π ρ hD hres q hR q' hqq _ hcs', ?_, ?_⟩
      · show ∀ p ∈ Δ.coeffGens (Δ.fieldsVanishingOn (ys ++ [x])) (Δ.stageGens q (ys ++ [x])) (recipWithTop (Δ.nextStageInvariant q (ys ++ [x]))),
          (π p.1, p.2) ∈ Δ'.coeffGens _ _ (recipWithTop (Δ'.nextStageInvariant q' (ys.map π)))
        rw [haN']; exact hn1
      · show ∀ p ∈ Δ'.coeffGens _ _ (recipWithTop (Δ'.nextStageInvariant q' (ys.map π))),
          MemNear q' ((reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn (ys ++ [x])) (Δ.stageGens q (ys ++ [x]))
                 (recipWithTop (Δ.nextStageInvariant q (ys ++ [x])))) p.2).map π) p.1
        rw [haN']; exact hn2

end res

end Foliation.AllRanks.Resolution.StageComparison

namespace Foliation.AllRanks.Resolution

open Resolution StageComparison

theorem StageComparison.invariantEqOneConsOfRestriction : InvariantEqOneConsOfRestriction'.{u} := by
  intro M M' _ _ Δ x Y Δ' π ρ q hD hD' hres hq hR
  have := hq
  have hres0 := hres
  obtain ⟨hxR, hYx, hsurj, hker, -, -, -, -, -, hR'⟩ := hres0
  have h1q : (1 : M) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h)
  have hxq : x ∈ q := hR hxR
  have hkerq : RingHom.ker π ≤ q := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hxq
  have hq' : (q.map π).IsPrime := Ideal.map_isPrime_of_surjective hsurj hkerq
  have hqq : (q.map π).comap π = q := by
    rw [Ideal.comap_map_of_surjective π hsurj, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.mpr hkerq
  have hR'q : Δ'.ideal ≤ q.map π := by rw [hR']; exact Ideal.map_mono hR
  have hYG : Y ∈ Δ.fieldsVanishingOn [] := by intro z hz; simp at hz
  have haN : Δ.nextStageInvariant q [] = 1 := by
    refine le_antisymm ?_ (ContactStages.one_le_nextStageInvariant_nil Δ q hR)
    have hmem : (1 : ℚ) ∈ Δ.orderRatios (Δ.fieldsVanishingOn []) (Δ.stageGens q []) q :=
      ⟨x, 1, 1, ⟨hxR, rfl⟩, ⟨Δ.action Y x, ⟨Y, hYG, x, Set.mem_singleton x, rfl⟩,
        by rw [hYx]; exact h1q⟩, by norm_num⟩
    simpa using ContactStages.nextStageInvariant_le_of_mem_orderRatios Δ q [] hmem
  have hcx : Δ.IsContactSystem q [x] := by
    refine ⟨trivial, by rw [haN]; exact WithTop.one_ne_top, ?_, Y, hYG, by rw [hYx]; exact h1q⟩
    show x ∈ Δ.stageCoeffRees q [] (Δ.nextStageInvariant q []) (recipWithTop (Δ.nextStageInvariant q []))
    rw [haN, recipWithTop_one]
    exact ContactStages.C_le_Cof Δ q [] 1 1 (fst_mem_rees_of_mem_gens (Δ.stageGens q []) (p := (x, 1)) ⟨hxR, rfl⟩ le_rfl)
  have hal : Δ.invariantList q [x] = [1] := by
    show Δ.invariantList q [] ++ [untopOrZero (Δ.nextStageInvariant q [])] = [1]
    rw [haN]; rfl
  obtain ⟨ws, hrun⟩ := exists_isCompleteContactSystem_append Δ q hD hR Δ.rank [x] hcx (by omega)
  obtain ⟨hc1, hl, hC⟩ := restriction_isContactSystem_invariantList_and_correspondence Δ x Y Δ' π ρ hD hres q hR (q.map π) hqq haN ws hrun.1
  have haN' : Δ'.nextStageInvariant (q.map π) (ws.map π) = Δ.nextStageInvariant q (ws ++ [x]) :=
    nextInvariant_eq_nextInvariant hC hqq (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q _).1 (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ' _ _).1 (ContactStages.orderRatios_eq_empty_or_exists_isLeast_at_stage Δ q _)
  have hrun' : Δ'.IsCompleteContactSystem (q.map π) (ws.map π) := ⟨hc1, by rw [haN']; exact hrun.2⟩
  obtain ⟨hn1, hn2⟩ := coeffGens_maps_and_memNear_map hC (ContactStages.positiveDegreeGens_and_finite_degrees_S Δ q _).1 (le_refl (0 : ℚ))
  have hJ : FiltrationEqAt (q.map π) (Δ'.terminalRees (q.map π) (ws.map π)) (fun e => (Δ.terminalRees q (ws ++ [x]) e).map π) :=
    filtrationEqAt_rees_map hn1 hn2
  have h2 := (ContactIndependence.invariantIndependentOfContacts Δ q hD hq hR).2 _ hrun
  have h2' := (ContactIndependence.invariantIndependentOfContacts Δ' (q.map π) hD' hq' hR'q).2 _ hrun'
  refine ⟨haN, hcx, fun e => StageStability.stageAlgebraEqInitialOfOrdersEqOne Δ q hD hq hR [x] hcx (by rw [hal]; simp) e, ?_, ?_⟩
  · rw [h2.1, hl, h2'.1]
  · exact filtrationEqAt_trans h2'.2 (filtrationEqAt_trans hJ (filtrationEqAt_map π hqq (filtrationEqAt_symm h2.2)))

end Foliation.AllRanks.Resolution
