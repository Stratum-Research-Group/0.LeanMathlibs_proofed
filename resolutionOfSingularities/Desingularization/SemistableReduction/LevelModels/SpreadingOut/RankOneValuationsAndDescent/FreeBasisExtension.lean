import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IntegralIndependentFamily
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : ValuedGround kk} (L : DiscretelyValuedSubfield g)

theorem isIntegralIndependentFamily_update {m : ℕ} {e : Fin (m + 1) → g.Eb} (he : IsIntegralIndependentFamily L e) {c : g.Eb} (hc : g.vE c ≤ 1)
    (a : Fin (m + 1) → g.Eb) (haE : ∀ j, a j ∈ L.E) (hca : c = ∑ j, a j * e j) (j1 : Fin (m + 1))
    (hmax : ∀ j, g.vE (a j) ≤ g.vE (a j1)) (hgt : 1 < g.vE (a j1)) (hj1 : j1 ≠ 0) :
    IsIntegralIndependentFamily L (Function.update e j1 c) ∧ MemIntegralSpan L (Function.update e j1 c) c ∧
      ∀ x, MemIntegralSpan L e x → MemIntegralSpan L (Function.update e j1 c) x := by
  have hpos : 0 < g.vE (a j1) := lt_trans zero_lt_one hgt
  have ha1 : a j1 ≠ 0 := by
    intro h; rw [h, map_zero] at hpos; exact lt_irrefl _ hpos
  have hq : ∀ j, g.vE (a j / a j1) ≤ 1 := fun j => by
    rw [map_div₀]; exact (div_le_one₀ hpos).mpr (hmax j)
  have hinv : g.vE (1 / a j1) ≤ 1 := by
    rw [map_div₀, map_one]; exact (div_le_one₀ hpos).mpr hgt.le
  have m1 : ∀ x y : ℝ≥0, x ≤ 1 → y ≤ 1 → x * y ≤ 1 := fun x y hx hy => by
    simpa using mul_le_mul hx hy zero_le zero_le_one
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Function.update_of_ne (Ne.symm hj1)]; exact he.1
  · intro j
    by_cases hj : j = j1
    · subst hj; rw [Function.update_self]; exact hc
    · rw [Function.update_of_ne hj]; exact he.2.1 j
  · intro d hd hsum
    rw [sum_mul_update_eq_add] at hsum
    set D : Fin (m + 1) → g.Eb := fun j => d j + d j1 * a j - if j = j1 then d j1 else 0 with hD
    have hDE : ∀ j, D j ∈ L.E := fun j => by
      simp only [hD]
      refine L.E.sub_mem (L.E.add_mem (hd j) (L.E.mul_mem (hd j1) (haE j))) ?_
      split_ifs
      · exact hd j1
      · exact L.E.zero_mem
    have hDsum : ∑ j, D j * e j = 0 := by
      have h1 : ∀ j, D j * e j = d j * e j + d j1 * (a j * e j) - (if j = j1 then d j1 * e j1 else 0) := by
        intro j; simp only [hD]; split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      rw [← hca]; linear_combination hsum
    have h0 := he.2.2 D hDE hDsum
    have hd1 : d j1 = 0 := by
      have h2 := h0 j1
      simp only [hD, if_true] at h2
      have h3 : d j1 * a j1 = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_right ha1
    intro j
    have h2 := h0 j
    simp only [hD, hd1, zero_mul, add_zero, ite_self, sub_zero] at h2
    exact h2
  · refine ⟨Pi.single j1 1, fun j => ?_, ?_⟩
    · by_cases hj : j = j1
      · subst hj; simp only [Pi.single_eq_same]; exact ⟨L.E.one_mem, (map_one g.vE).le⟩
      · rw [Pi.single_eq_of_ne hj]; exact ⟨L.E.zero_mem, by simp⟩
    · rw [Finset.sum_eq_single j1 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp
  · rintro x ⟨b, hb, hx⟩
    set B : Fin (m + 1) → g.Eb := fun j => b j - b j1 * (a j / a j1) + if j = j1 then b j1 * (1 / a j1) else 0
      with hB
    refine ⟨B, fun j => ⟨?_, ?_⟩, ?_⟩
    · simp only [hB]
      refine L.E.add_mem (L.E.sub_mem (hb j).1 (L.E.mul_mem (hb j1).1 (L.E.div_mem (haE j) (haE j1)))) ?_
      split_ifs
      · exact L.E.mul_mem (hb j1).1 (L.E.div_mem L.E.one_mem (haE j1))
      · exact L.E.zero_mem
    · simp only [hB]
      refine g.vE.map_add_le (g.vE.map_sub_le (hb j).2 ?_) ?_
      · rw [map_mul]; exact m1 _ _ (hb j1).2 (hq j)
      · split_ifs
        · rw [map_mul]; exact m1 _ _ (hb j1).2 hinv
        · simp
    · rw [sum_mul_update_eq_add]
      have h1 : ∀ j, B j * e j = b j * e j - b j1 * (1 / a j1) * (a j * e j) +
          (if j = j1 then b j1 * (1 / a j1) * e j1 else 0) := by
        intro j; simp only [hB]; split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq']
      simp only [hB, Finset.mem_univ, if_true]
      rw [← hca, ← hx, div_self ha1]
      ring

theorem exists_isIntegralIndependentFamily_extending {m : ℕ} {e : Fin (m + 1) → g.Eb} (he : IsIntegralIndependentFamily L e) {c : g.Eb} (hc : g.vE c ≤ 1) :
    ∃ (m' : ℕ) (e' : Fin (m' + 1) → g.Eb), IsIntegralIndependentFamily L e' ∧ MemIntegralSpan L e' c ∧ ∀ x, MemIntegralSpan L e x → MemIntegralSpan L e' x := by
  by_cases hdep : ∃ a : Fin (m + 1) → g.Eb, (∀ j, a j ∈ L.E) ∧ c = ∑ j, a j * e j
  · obtain ⟨a, haE, hca⟩ := hdep
    by_cases hsmall : ∀ j, g.vE (a j) ≤ 1
    · exact ⟨m, e, he, ⟨a, fun j => ⟨haE j, hsmall j⟩, hca⟩, fun x hx => hx⟩
    · obtain ⟨j1, hj1, hmax, hgt⟩ := exists_ne_zero_one_lt_valuation_max_coeff L he hc a hca hsmall
      obtain ⟨r1, r2, r3⟩ := isIntegralIndependentFamily_update L he hc a haE hca j1 hmax hgt hj1
      exact ⟨m, _, r1, r2, r3⟩
  · obtain ⟨r1, r2, r3⟩ := isIntegralIndependentFamily_snoc L he hc hdep
    exact ⟨m + 1, _, r1, r2, r3⟩

theorem exists_isIntegralIndependentFamily_memIntegralSpan : ∀ (n : ℕ) (c : Fin n → g.Eb), (∀ i, g.vE (c i) ≤ 1) →
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb), IsIntegralIndependentFamily L e ∧ ∀ i, MemIntegralSpan L e (c i) := by
  intro n
  induction n with
  | zero =>
    intro c _
    refine ⟨0, fun _ => 1, ⟨rfl, fun _ => (map_one g.vE).le, ?_⟩, fun i => i.elim0⟩
    intro a _ hsum j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    simpa using hsum
  | succ n ih =>
    intro c hc
    obtain ⟨m, e, he, hs⟩ := ih (fun i => c i.castSucc) (fun i => hc _)
    obtain ⟨m', e', he', hc', hmono⟩ := exists_isIntegralIndependentFamily_extending L he (hc (Fin.last n))
    refine ⟨m', e', he', fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => exact hc'
    | cast i => exact hmono _ (hs i)

end

theorem existsFreeBasisStartingWithOne : ExistsFreeBasisStartingWithOne.{u} := by
  intro kk _ g L n c hc
  obtain ⟨m, e, ⟨h0, hb, hind⟩, hs⟩ := exists_isIntegralIndependentFamily_memIntegralSpan L n c hc
  choose a ha hca using hs
  exact ⟨m, e, a, h0, hb, hind, fun i j => ha i j, hca⟩

end Desingularization.SemistableReduction.LevelSubrings
