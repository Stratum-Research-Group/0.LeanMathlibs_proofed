import Desingularization.SemistableReduction.TaylorPolydiscs.FrobeniusCoefficients
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]
lemma norm_sub_le_max (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

lemma norm_eq_of_norm_sub_lt {w d : E} (h : ‖w - d‖ < ‖w‖) : ‖d‖ = ‖w‖ := by
  have h1 : ‖d‖ ≤ ‖w‖ := by
    have := norm_sub_le_max w (w - d)
    rw [sub_sub_cancel, max_eq_left h.le] at this; exact this
  refine le_antisymm h1 (not_lt.mp fun h2 => ?_)
  have := norm_sub_le_max d (d - w)
  rw [sub_sub_cancel] at this
  have e : ‖d - w‖ = ‖w - d‖ := norm_sub_rev _ _
  rw [e] at this
  exact absurd (lt_of_le_of_lt this (max_lt h2 h)) (lt_irrefl _)
end

section
variable {P E : Type u} [NormedField P] [NormedField E] [IsUltrametricDist E] [NormedAlgebra P E]
  {p : ℕ} [Fact p.Prime] [CharP P p] {m : ℕ} (y : Fin m → E)

lemma exists_eq_aeval_div_aeval {f : E} (hf : f ∈ IntermediateField.adjoin P (Set.range y)) :
    ∃ A Q : MvPolynomial (Fin m) P, MvPolynomial.aeval y Q ≠ 0 ∧
    f = MvPolynomial.aeval y A / MvPolynomial.aeval y Q := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_range_iff P y f).mp hf
  by_cases hs : MvPolynomial.aeval y s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, rfl⟩

lemma aeval_mem (A : MvPolynomial (Fin m) P) :
    MvPolynomial.aeval y A ∈ IntermediateField.adjoin P (Set.range y) := by
  rw [MvPolynomial.aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => IntermediateField.algebraMap_mem _ _)
    fun i => IntermediateField.subset_adjoin P _ ⟨i, rfl⟩

lemma norm_pow_char_le_norm_sub (hy : ∀ a, ‖y a‖ ≤ 1)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖)
    (G1 Q : MvPolynomial (Fin m) P) (hG1 : ∀ v : Fin m →₀ ℕ, (∀ i, p ∣ v i) → G1.coeff v = 0)
    (hQ : MvPolynomial.aeval y Q ≠ 0) {d : E} (hd : d ∈ IntermediateField.adjoin P (Set.range y)) :
    ‖d‖ ^ p ≤ ‖MvPolynomial.aeval y G1 / MvPolynomial.aeval y Q ^ p - d ^ p‖ := by
  obtain ⟨D, S, hS, rfl⟩ := exists_eq_aeval_div_aeval y hd
  set T := D * Q
  obtain ⟨J0, hJ0⟩ := exists_norm_aeval_le_norm_coeff y hy T
  have hc : (G1 * S ^ p - T ^ p).coeff (p • J0) = - T.coeff J0 ^ p := by
    rw [MvPolynomial.coeff_sub, coeff_mul_pow_char_smul_eq_zero G1 S hG1, coeff_pow_char_smul]; ring
  have claim : ‖MvPolynomial.aeval y T‖ ^ p ≤ ‖MvPolynomial.aeval y (G1 * S ^ p - T ^ p)‖ := by
    calc ‖MvPolynomial.aeval y T‖ ^ p ≤ ‖T.coeff J0‖ ^ p := pow_le_pow_left₀ (norm_nonneg _) hJ0 p
      _ = ‖(G1 * S ^ p - T ^ p).coeff (p • J0)‖ := by rw [hc, norm_neg, norm_pow]
      _ ≤ _ := hG _ _
  simp only [T, map_sub, map_mul, map_pow] at claim
  set g1 := MvPolynomial.aeval y G1
  set q := MvPolynomial.aeval y Q
  set s := MvPolynomial.aeval y S
  set dd := MvPolynomial.aeval y D
  have e : g1 / q ^ p - (dd / s) ^ p = (g1 * s ^ p - (dd * q) ^ p) / (q * s) ^ p := by
    rw [div_pow, div_sub_div _ _ (pow_ne_zero p hQ) (pow_ne_zero p hS)]; ring
  rw [e]
  simp only [norm_div, norm_pow, div_pow]
  rw [norm_mul, div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr hS) _)
      (pow_pos (mul_pos (norm_pos_iff.mpr hQ) (norm_pos_iff.mpr hS)) _)]
  rw [norm_mul] at claim
  calc ‖dd‖ ^ p * (‖q‖ * ‖s‖) ^ p = (‖dd‖ * ‖q‖) ^ p * ‖s‖ ^ p := by ring
    _ ≤ ‖g1 * s ^ p - (dd * q) ^ p‖ * ‖s‖ ^ p :=
        mul_le_mul_of_nonneg_right claim (pow_nonneg (norm_nonneg _) _)

lemma mem_closure_of_pow_char_mem_closure [IsAlgClosed P] (hy : ∀ a, ‖y a‖ ≤ 1)
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ ‖MvPolynomial.aeval y G‖)
    (himm : ∀ x : E, x ≠ 0 → ∃ c ∈ IntermediateField.adjoin P (Set.range y), ‖x - c‖ < ‖x‖)
    (z : E)
    (hz : z ^ p ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E)) :
    z ∈ closure (IntermediateField.adjoin P (Set.range y) : Set E) := by
  have hp := (Fact.out : p.Prime)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap P E).injective p
  rw [Metric.mem_closure_iff] at hz ⊢
  intro ε hε
  obtain ⟨f, hf, hdist⟩ := hz (ε ^ p) (pow_pos hε p)
  rw [dist_eq_norm] at hdist
  obtain ⟨A, Q, hQ, rfl⟩ := exists_eq_aeval_div_aeval y hf
  obtain ⟨R, G1, hdec, hG1⟩ := exists_eq_pow_char_add (p := p) (A * Q ^ (p - 1))
  set q := MvPolynomial.aeval y Q
  set a := MvPolynomial.aeval y R / q
  have ha : a ∈ IntermediateField.adjoin P (Set.range y) :=
    div_mem (aeval_mem y R) (aeval_mem y Q)
  have hid : MvPolynomial.aeval y A / q - a ^ p = MvPolynomial.aeval y G1 / q ^ p := by
    have h1 : MvPolynomial.aeval y A * q ^ (p - 1) =
        MvPolynomial.aeval y R ^ p + MvPolynomial.aeval y G1 := by
      have := congrArg (MvPolynomial.aeval y) hdec
      simpa [map_add, map_mul, map_pow] using this
    have hp1 : q ^ p = q ^ (p - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    simp only [a, div_pow]
    rw [hp1]
    field_simp
    linear_combination h1
  refine ⟨a, ha, ?_⟩
  rw [dist_eq_norm]
  set w := z - a
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact hε
  obtain ⟨d, hd, hwd⟩ := himm w hw
  have hnd : ‖d‖ = ‖w‖ := norm_eq_of_norm_sub_lt hwd
  have h1 : ‖w ^ p - d ^ p‖ < ‖w‖ ^ p := by
    rw [← sub_pow_char, norm_pow]
    exact pow_lt_pow_left₀ hwd (norm_nonneg _) hp.ne_zero
  have h2 := norm_pow_char_le_norm_sub y hy hG G1 Q hG1 hQ hd
  have e : MvPolynomial.aeval y G1 / q ^ p - d ^ p =
      (w ^ p - d ^ p) - (z ^ p - MvPolynomial.aeval y A / q) := by
    rw [← hid]; simp only [w]; rw [sub_pow_char]; ring
  rw [e, hnd] at h2
  have h3 : ‖w‖ ^ p ≤ ‖z ^ p - MvPolynomial.aeval y A / q‖ := by
    by_contra hcon
    push Not at hcon
    have := norm_sub_le_max (w ^ p - d ^ p) (z ^ p - MvPolynomial.aeval y A / q)
    exact absurd (lt_of_le_of_lt (h2.trans this) (max_lt h1 hcon)) (lt_irrefl _)
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hp.ne_zero).mp (lt_of_le_of_lt h3 hdist)

end
end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian
