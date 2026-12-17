import Foliation.AllRanks.Resolution.StagesIndependentOfContactsConditional
import Foliation.AllRanks.Resolution.StagesDependOnReesAlgebra

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution.ContactIndependence

open Resolution

section b
variable {M : Type*} [CommRing M] (Δ : DerivationDatum M) (q : Ideal M) [hq : q.IsPrime]

lemma recipWithTop_nextInvariant_nonneg {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} (hS : PositiveDegreeGens S) :
    0 ≤ recipWithTop (Δ.nextInvariant G S q) := by
  rw [DerivationDatum.nextInvariant]
  split_ifs with hex
  · rw [recipWithTop_coe]
    have := orderRatios_nonneg Δ q hS _ (Classical.choose_spec hex).1
    positivity
  · exact le_rfl

lemma coeffGens_degrees_finite {G : Set (Fin Δ.rank → M)} {S : Set (M × ℚ)} (hfin : (Prod.snd '' S).Finite)
    {ι : ℚ} (hι : 0 ≤ ι) : (Prod.snd '' Δ.coeffGens G S ι).Finite := by
  rcases hι.lt_or_eq with hpos | hzero
  · apply Set.Finite.subset (hfin.biUnion
      (fun b _ => (Set.finite_Iic ⌊b / ι⌋₊).image (fun m : ℕ => b - m * ι)))
    rintro _ ⟨p, ⟨g, b, m, hgb, -, hp, hp0⟩, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_Iic]
    refine ⟨b, ⟨(g, b), hgb, rfl⟩, m, ?_, hp.symm⟩
    apply Nat.le_floor
    rw [hp] at hp0
    rw [le_div_iff₀ hpos]; linarith
  · apply Set.Finite.subset hfin
    rintro _ ⟨p, ⟨g, b, m, hgb, -, hp, -⟩, rfl⟩
    exact ⟨(g, b), hgb, by rw [hp, ← hzero]; simp⟩

lemma s_degrees_finite : ∀ xs : List M, (Prod.snd '' Δ.stageGens q xs).Finite
  | [] => by
    apply Set.Finite.subset (Set.finite_singleton (1 : ℚ))
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2
  | _ :: ys => coeffGens_degrees_finite Δ (s_degrees_finite ys) (recipWithTop_nextInvariant_nonneg Δ q (positiveDegreeGens_s Δ q ys))

lemma filtrationNontrivialAt_cof_iff (xs : List M) (a : WithTop ℚ) (ha : 0 < a) :
    FiltrationNontrivialAt q (Δ.stageCoeffRees q xs a) ↔ a ≤ Δ.nextStageInvariant q xs := by
  show FiltrationNontrivialAt q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) (recipWithTop a))) ↔
    a ≤ Δ.nextInvariant (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q
  rw [filtrationNontrivialAt_rees_coeffGens_iff Δ q (positiveDegreeGens_s Δ q xs) a ha]
  by_cases hne : (Δ.orderRatios (Δ.fieldsVanishingOn xs) (Δ.stageGens q xs) q).Nonempty
  · obtain ⟨ρ, hρ⟩ := exists_isLeast_orderRatios Δ q (positiveDegreeGens_s Δ q xs) (s_degrees_finite Δ q xs) hne
    rw [nextInvariant_eq_of_isLeast Δ q hρ]
    constructor
    · intro h; exact h ρ hρ.1
    · intro h x hx; exact h.trans (by exact_mod_cast hρ.2 hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [nextInvariant_eq_top_of_orderRatios_eq_empty Δ q hne, hne]
    simp

lemma max_a_one_le_nextStageInvariant (hR : Δ.ideal ≤ q) : ∀ xs : List M, Δ.IsContactSystem q xs → max (Δ.stageInvariant q xs) 1 ≤ Δ.nextStageInvariant q xs
  | [], _ => by
    show max (1 : WithTop ℚ) 1 ≤ Δ.nextStageInvariant q []
    rw [max_self, ← filtrationNontrivialAt_cof_iff Δ q [] 1 zero_lt_one]
    show FiltrationNontrivialAt q (reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn []) (Δ.stageGens q []) (recipWithTop 1)))
    rw [filtrationNontrivialAt_rees_coeffGens_iff Δ q (positiveDegreeGens_s Δ q []) 1 zero_lt_one]
    rintro ρ ⟨g, b, m, hgb, ⟨y, hy, hyq⟩, rfl⟩
    obtain ⟨hg, hb⟩ := hgb
    simp only at hg hb
    cases m with
    | zero =>
      exact absurd (by simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy; rw [hy]; exact hR hg) hyq
    | succ m =>
      rw [hb]
      have : (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) / 1 := by
        rw [div_one]; push_cast; linarith [(Nat.cast_nonneg m : (0:ℚ) ≤ m)]
      exact_mod_cast this
  | y :: ys, hc => by
    have ih := max_a_one_le_nextStageInvariant hR ys hc.1
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hc.2.1
    have h1 : (1 : WithTop ℚ) ≤ Δ.nextStageInvariant q ys := (le_max_right _ _).trans ih
    have ha : 0 < Δ.nextStageInvariant q ys := lt_of_lt_of_le zero_lt_one h1
    have hnt : FiltrationNontrivialAt q (Δ.stageCoeffRees q ys (Δ.nextStageInvariant q ys)) := (filtrationNontrivialAt_cof_iff Δ q ys _ ha).mpr le_rfl
    have hsub : ∀ e, Δ.stageCoeffRees q (y :: ys) (Δ.nextStageInvariant q ys) e ≤ Δ.stageCoeffRees q ys (Δ.nextStageInvariant q ys) e := by
      apply rees_coeffGens_le_of_gens_mem Δ (isReesFiltration_rees _)
      · intro p hp; exact mem_rees_of_mem hp
      · intro η hη
        exact hasDegree_rees_coeffGens Δ (recipWithTop_nonneg _ ha.le) η (mem_g_drop Δ 1 hη)
    have hnt' : FiltrationNontrivialAt q (Δ.stageCoeffRees q (y :: ys) (Δ.nextStageInvariant q ys)) := fun e he => (hsub e).trans (hnt e he)
    have h2 : Δ.nextStageInvariant q ys ≤ Δ.nextStageInvariant q (y :: ys) := (filtrationNontrivialAt_cof_iff Δ q (y :: ys) _ ha).mp hnt'
    exact max_le h2 (h1.trans h2)

end b

theorem nonTrivStagesAndOrderGrowth : NonTrivStagesAndOrderGrowth.{u} := by
  intro M _ Δ q hD hq hR xs hxs
  exact ⟨fun a ha => filtrationNontrivialAt_cof_iff Δ q xs a ha, max_a_one_le_nextStageInvariant Δ q hR xs hxs⟩

theorem invariantIndependentOfContacts_of_reesClosureIsLeastStable (h1a : AnyUniverse.ReesClosureIsLeastStable.{u}) : AnyUniverse.InvariantIndependentOfContacts.{u} := invariantIndependentOfContacts_of_reesClosureIsLeastStable_of_nonTrivStagesAndOrderGrowth h1a nonTrivStagesAndOrderGrowth

end Foliation.AllRanks.Resolution.ContactIndependence
