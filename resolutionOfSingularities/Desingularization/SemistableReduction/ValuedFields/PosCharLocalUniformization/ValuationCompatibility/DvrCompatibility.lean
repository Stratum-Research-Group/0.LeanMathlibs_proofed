import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.HenselizationMembership
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem compatibility_of_dvr (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    linkDimension p w C := by
  intro hp hS r s x W θ K _ hK hO hN y hy hI
  have : CharP Ω p := hS.1
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hLK : grothendieckGroup C x W θ ≤ K := fun b hb => by
    have : b ∈ (K : Set Ω) := by rw [hK]; exact mem_henselization_of_mem w _ hb
    exact this
  have hya : y ^ p - y ∈ henselization w (grothendieckGroup C x W θ) := by rw [← hK]; exact hy
  obtain ⟨a0, ha0, hae⟩ := hya.2 1 one_pos
  obtain ⟨h, hh, c, hcK, hc0, hca⟩ := hN a0 ha0
  have hhK : h ∈ K := hLK hh
  let I0 : Fin r ⊕ Fin s → Fin p := fun _ => ⟨0, hp.pos⟩
  have ht0 : uniformizerMonomial (Sum.elim x W) I0 = 1 := by simp [uniformizerMonomial, I0]
  obtain ⟨A, hAdef⟩ : ∃ A, A = a0 - (h ^ p - h) := ⟨_, rfl⟩
  rw [← hAdef] at hca
  obtain ⟨e, hedef⟩ : ∃ e, e = y ^ p - y - a0 := ⟨_, rfl⟩
  rw [← hedef] at hae
  obtain ⟨y', hy'def⟩ : ∃ y', y' = y - h := ⟨_, rfl⟩
  have hy'eq : y' ^ p - y' = A + e := by
    rw [hy'def, hAdef, hedef, sub_pow_char]; ring
  have hsubK : ∀ b ∈ K, b ∈ IntermediateField.adjoin K ({y} : Set Ω) := fun b hb => by
    simpa using (IntermediateField.adjoin K ({y} : Set Ω)).algebraMap_mem ⟨b, hb⟩
  have hy'mem : y' ∈ IntermediateField.adjoin K ({y} : Set Ω) := by
    rw [hy'def]
    exact sub_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton y)) (hsubK h hhK)
  rcases le_or_gt (w y') 1 with hle | hgt
  · obtain ⟨b, hbK, hb1⟩ : ∃ b ∈ K, w (y' - b) < 1 := by
      rcases hle.lt_or_eq with hlt | heq
      · exact ⟨0, zero_mem K, by simpa using hlt⟩
      · have hne : y' ≠ 0 := by rintro h0; simp [h0] at heq
        obtain ⟨b, hbK, hb⟩ := hI _ hy'mem hne
        exact ⟨b, hbK, heq ▸ hb⟩
    obtain ⟨z, hzdef⟩ : ∃ z, z = y' - b := ⟨_, rfl⟩
    rw [← hzdef] at hb1
    have hzK : z ^ p - z ∈ K := by
      have : z ^ p - z = (y ^ p - y) - (h ^ p - h) - (b ^ p - b) := by
        rw [hzdef, hy'def, sub_pow_char, sub_pow_char]; ring
      rw [this]
      exact sub_mem (sub_mem hy (sub_mem (pow_mem hhK p) hhK)) (sub_mem (pow_mem hbK p) hbK)
    have hit : ∀ n : ℕ, z + ∑ k ∈ Finset.range n, (z ^ p - z) ^ (p ^ k) = z ^ (p ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_mul, ← ih, add_pow_char, sum_pow_char, Finset.sum_range_succ', pow_zero,
          pow_one]
        simp only [← pow_mul, ← pow_succ]
        ring
    have hcl : ∀ ε : ℝ≥0, 0 < ε → ∃ b' ∈ K, w (z - b') < ε := by
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hb1
      refine ⟨-∑ k ∈ Finset.range n, (z ^ p - z) ^ (p ^ k),
        neg_mem (sum_mem fun k _ => pow_mem hzK _), ?_⟩
      rw [sub_neg_eq_add, hit n, map_pow]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) hb1.le
        (Nat.lt_pow_self hp.one_lt).le) hn
    have hzK' : z ∈ K := mem_of_mem_closure p hp w (grothendieckGroup C x W θ) K hK hzK rfl hcl
    have : y = z + b + h := by rw [hzdef, hy'def]; ring
    rw [this]
    exact add_mem (add_mem hzK' hbK) hhK
  · exfalso
    have hne : y' ≠ 0 := by rintro h0; simp [h0] at hgt
    obtain ⟨b, hbK, hb⟩ := hI _ hy'mem hne
    obtain ⟨d, hdK, hbd⟩ := hO.1 b hbK
    have hwb : w b = w y' := by
      have : b = y' - (y' - b) := by ring
      rw [this]; exact w.map_sub_eq_of_lt_left hb
    have hpow : w y' < w y' ^ p := by
      simpa using pow_lt_pow_right₀ hgt hp.one_lt
    have h1p : 1 < w y' ^ p := one_lt_pow₀ hgt hp0
    have hwA : w A = w y' ^ p := by
      have h1 : w (y' ^ p - y') = w y' ^ p := by
        rw [w.map_sub_eq_of_lt_left (by rw [map_pow]; exact hpow), map_pow]
      have h2 : w e < w (A + e) := by rw [← hy'eq, h1]; exact lt_trans hae h1p
      have : A = (A + e) - e := by ring
      rw [this, w.map_sub_eq_of_lt_left h2, ← hy'eq, h1]
    have : Nonempty (Fin r ⊕ Fin s → Fin p) := ⟨I0⟩
    obtain ⟨I1, -, hI1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun I => w (uniformizerMonomial (Sum.elim x W) I * c I ^ p))
    have hAsup : w A = w (uniformizerMonomial (Sum.elim x W) I1 * c I1 ^ p) := by
      rw [hca, hO.2 _ (fun I => hLK (hcK I)), hI1]
    have hI1ne : I1 ≠ I0 := by
      intro h1
      have hpos : (0 : ℝ≥0) < w y' ^ p := lt_trans zero_lt_one h1p
      rw [← hwA, hAsup, h1, hc0 I0 (fun j => rfl), zero_pow hp0, mul_zero, map_zero] at hpos
      exact lt_irrefl _ hpos
    let g : (Fin r ⊕ Fin s → Fin p) → Ω := fun I => c I + d I - if I = I0 then b else 0
    have hgK : ∀ I, g I ∈ K := fun I => by
      refine sub_mem (add_mem (hLK (hcK I)) (hdK I)) ?_
      split_ifs
      · exact hbK
      · exact zero_mem K
    have hgsum : ∑ I, uniformizerMonomial (Sum.elim x W) I * g I ^ p = A + b - b ^ p := by
      have hterm : ∀ I, uniformizerMonomial (Sum.elim x W) I * g I ^ p = uniformizerMonomial (Sum.elim x W) I * c I ^ p +
          uniformizerMonomial (Sum.elim x W) I * d I ^ p - (if I = I0 then b ^ p else 0) := by
        intro I
        simp only [g]
        rw [sub_pow_char, add_pow_char]
        split_ifs with hI0
        · rw [hI0, ht0]; ring
        · rw [zero_pow hp0]; ring
      rw [Finset.sum_congr rfl (fun I _ => hterm I), Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← hca, ← hbd, Finset.sum_ite_eq' Finset.univ I0, if_pos (Finset.mem_univ _)]
    have hdsmall : w (uniformizerMonomial (Sum.elim x W) I1 * d I1 ^ p) <
        w (uniformizerMonomial (Sum.elim x W) I1 * c I1 ^ p) := by
      have h1 : w (uniformizerMonomial (Sum.elim x W) I1 * d I1 ^ p) ≤ w b := by
        rw [hbd, hO.2 _ hdK]
        exact Finset.le_sup (f := fun I => w (uniformizerMonomial (Sum.elim x W) I * d I ^ p)) (Finset.mem_univ I1)
      rw [← hAsup, hwA]
      exact lt_of_le_of_lt (h1.trans hwb.le) hpow
    have hge : w (uniformizerMonomial (Sum.elim x W) I1 * c I1 ^ p) ≤ w (A + b - b ^ p) := by
      rw [← hgsum, hO.2 _ hgK]
      refine le_trans ?_ (Finset.le_sup (f := fun I => w (uniformizerMonomial (Sum.elim x W) I * g I ^ p))
        (Finset.mem_univ I1))
      simp only [g, if_neg hI1ne, sub_zero]
      exact le_of_eq (by rw [add_pow_char, mul_add, w.map_add_eq_of_lt_left hdsmall])
    have hlt : w (A + b - b ^ p) < w y' ^ p := by
      have : A + b - b ^ p = ((y' - b) ^ p - (y' - b)) - e := by
        rw [sub_pow_char]; linear_combination -hy'eq
      rw [this, sub_eq_add_neg]
      refine w.map_add_lt ?_ (by rw [w.map_neg]; exact lt_trans hae h1p)
      rw [sub_eq_add_neg]
      refine w.map_add_lt ?_ ?_
      · rw [map_pow]; exact pow_lt_pow_left₀ hb (by positivity) hp0
      · rw [w.map_neg]; exact lt_trans hb hpow
    have hfin := hge
    rw [← hAsup, hwA] at hfin
    exact lt_irrefl _ (lt_of_le_of_lt hfin hlt)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm
