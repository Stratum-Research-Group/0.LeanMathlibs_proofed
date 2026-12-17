import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Recentering
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance

open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
variable {ρ : ℝ} {τ : Fin j → series j P}

lemma comp_sum_right (hτ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ι : Type*} (s : Finset ι)
    (F : ι → series j P) (hF : ∀ i, IsBounded (F i)) : comparison τ (∑ i ∈ s, F i) = ∑ i ∈ s, comparison τ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comp_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      comp_add hτ hρ0 hρ1 (hF b) (hasBoundedCoeffs_sum _ _ fun i _ => hF i), ih]

lemma comp_pow_right (hτ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : series j P} (hf : IsBounded f) (n : ℕ) :
    comparison τ (f ^ n) = comparison τ f ^ n := by
  induction n with
  | zero => simp [comp_one]
  | succ n ih => rw [pow_succ, comp_mul hτ hρ0 hρ1 (hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma comp_sub_right (hτ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : series j P} (hf : IsBounded f)
    (hg : IsBounded g) : comparison τ (f - g) = comparison τ f - comparison τ g := by
  have key := comp_add hτ hρ0 hρ1 (hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at key
  exact eq_sub_of_add_eq key.symm

noncomputable def trace (a : Fin j) (π : P) : Fin j → series j P := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter (Pi.single a π)

lemma isAdmissible_translate (a : Fin j) {π : P} (hπ : ‖π‖ < 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ‖π‖ (trace a π) :=
  isAdmissible_recenter hπ.le fun m => by
    by_cases h : m = a
    · subst h; simp
    · simp [h]

lemma comp_translate_X (a : Fin j) (π : P) (n : Fin j) :
    comparison (trace a π) (X n) = if n = a then C π + X a else X n := by
  rw [comp_X, trace, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter]
  by_cases h : n = a
  · subst h; simp
  · simp [h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma comp_translate_specialize (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (n : Fin j) :
    comparison (trace a π) (artinSchreier p a π n) = artinSchreier p a π n := by
  have hT := isAdmissible_translate a hπ
  have h0 := norm_nonneg π
  by_cases h : n = a
  · subst h
    have := charP_powerSeries (j := j) (P := P) p
    rw [aeval_self, comp_sub_right hT h0 hπ (hasBoundedCoeffs_pow (hasBoundedCoeffs_X _) _) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X _)),
      comp_pow_right hT h0 hπ (hasBoundedCoeffs_X _), comp_C_mul, comp_translate_X n π n, if_pos rfl, add_pow_char,
      ← map_pow, ← pow_sub_one_mul hp.out.ne_zero π, map_mul]
    ring
  · rw [aeval_ne_zero p π h, comp_translate_X a π n, if_neg h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma binomial_expansion_finite (a : Fin j) (π : P) {m : ℕ} (hm : m < p) :
    (C π + X a : series j P) ^ m =
      ∑ k : Fin p, C (((m.choose k : ℕ) : P) * π ^ (m - k)) * X a ^ (k : ℕ) := by
  rw [add_comm, add_pow,
    Fin.sum_univ_eq_sum_range (fun k => C (((m.choose k : ℕ) : P) * π ^ (m - k)) * X a ^ k) p]
  have hsub : Finset.range (m + 1) ⊆ Finset.range p := fun k hk => by
    simp only [Finset.mem_range] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, map_natCast]; ring
  · intro k _ hk'
    simp only [Finset.mem_range, not_lt] at hk'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, map_zero, zero_mul]

lemma comp_translate_monomial (a : Fin j) {π : P} (hπ : ‖π‖ < 1) {G : Fin p → series j P} (hG : ∀ m, IsBounded (G m)) :
    comparison (trace a π) (term p a (artinSchreier p a π) G) = term p a (artinSchreier p a π) fun k =>
      ∑ m : Fin p, C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) * G m := by
  have hT := isAdmissible_translate a hπ
  have h0 := norm_nonneg π
  have hA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  have hA' : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible ‖π‖ (artinSchreier p a π) := isAdmissible_mono hA h0
  have hc : ∀ g, IsBounded g → comparison (trace a π) (comparison (artinSchreier p a π) g) = comparison (artinSchreier p a π) g := fun g hg => by
    rw [comp_comp hT hA' h0 hπ hg]; congr 1; funext n; exact comp_translate_specialize a hπ n
  have hbS : ∀ g, IsBounded g → IsBounded (comparison (artinSchreier p a π) g) := fun g hg =>
    hasBoundedCoeffs_comp hA le_rfl zero_le_one hg
  unfold term
  rw [comp_sum_right hT h0 hπ _ _ (fun m => hasBoundedCoeffs_mul (hbS _ (hG m)) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _))]
  have e1 : ∀ m : Fin p, comparison (trace a π) (comparison (artinSchreier p a π) (G m) * X a ^ (m : ℕ)) =
      ∑ k : Fin p, comparison (artinSchreier p a π) (G m) * (C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) *
        X a ^ (k : ℕ)) := fun m => by
    rw [comp_mul hT h0 hπ (hbS _ (hG _)) (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) _), hc _ (hG _),
      comp_pow_right hT h0 hπ (hasBoundedCoeffs_X a), comp_translate_X a π a, if_pos rfl, binomial_expansion_finite a π m.2, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun m _ => e1 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [compose_sum hA _ _ (fun m => hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hG m)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [comp_C_mul]; ring

lemma eq_zero_of_C_mul {c : P} (hc : c ≠ 0) {g : series j P} (h : C c * g = 0) : g = 0 := by
  ext J
  have hJ := congrArg (coeff J) h
  rw [coeff_C_mul, map_zero] at hJ
  rw [map_zero]
  exact (mul_eq_zero.1 hJ).resolve_left hc

theorem specialize_div (a : Fin j) {π : P} (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {f : series j P} (hf : IsBounded f)
    (hinv : comparison (trace a π) f = f) : ∃ g, IsBounded g ∧ f = comparison (artinSchreier p a π) g := by
  obtain ⟨G, hG, hTG⟩ := exists_termSeries (p := p) (a := a) hπ hf
  have hA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.IsAdmissible 0 (artinSchreier p a π) := isAdmissible_aeval p hp.out.one_lt.le a hπ.le
  set H : Fin p → series j P := fun k =>
    ∑ m : Fin p, C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) * G m with hH
  have hHb : ∀ k, IsBounded (H k) := fun k => hasBoundedCoeffs_sum _ _ fun m _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hG m)
  have heq : ∀ k, H k = G k := by
    have e : term p a (artinSchreier p a π) (H - G) = 0 := by
      rw [termSeries_sub hA hHb hG, hH, ← comp_translate_monomial a hπ hG, hTG, hinv, sub_self]
    intro k
    have hle := supNorm_le_termSeries (a := a) hπ (G := H - G) (fun m => hasBoundedCoeffs_sub (hHb m) (hG m)) k
    rw [e, supNorm_zero] at hle
    have h2 := eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub (hHb k) (hG k)) (le_antisymm hle (supNorm_nonneg _))
    exact sub_eq_zero.1 h2
  have hstep : ∀ k : Fin p, 1 ≤ (k : ℕ) → (∀ m : Fin p, k < m → G m = 0) → G k = 0 := by
    intro k hk hgt
    set k1 : Fin p := ⟨(k : ℕ) - 1, by omega⟩ with hk1
    have hne : k1 ≠ k := by intro h; rw [Fin.ext_iff] at h; simp only [hk1] at h; omega
    have e := heq k1
    rw [hH] at e
    simp only at e
    rw [Fintype.sum_eq_add k1 k hne] at e
    · have c1 : ((k1 : ℕ).choose (k1 : ℕ)) = 1 := Nat.choose_self _
      have c2 : ((k : ℕ).choose (k1 : ℕ)) = k := by
        simp only [hk1]; rw [Nat.choose_symm_of_eq_add]; · exact Nat.choose_one_right _
        omega
      have c3 : (k : ℕ) - (k1 : ℕ) = 1 := by simp only [hk1]; omega
      rw [c1, c2, c3, Nat.sub_self, pow_zero, pow_one, Nat.cast_one, one_mul, map_one, one_mul,
        add_eq_left] at e
      refine eq_zero_of_C_mul ?_ e
      refine mul_ne_zero ?_ hπ0
      intro hk0
      rw [CharP.cast_eq_zero_iff P p] at hk0
      exact absurd (Nat.le_of_dvd (by omega) hk0) (by omega)
    · intro m ⟨hm1, hm2⟩
      by_cases hlt : (m : ℕ) < (k1 : ℕ)
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, map_zero, zero_mul]
      · have hkm : k < m := by
          rw [Fin.lt_iff_val_lt_val]
          have h1 : (m : ℕ) ≠ k1 := fun h => hm1 (Fin.ext h)
          have h2 : (m : ℕ) ≠ k := fun h => hm2 (Fin.ext h)
          simp only [hk1] at hlt h1; omega
        rw [hgt m hkm, mul_zero]
  have hall : ∀ d : ℕ, ∀ k : Fin p, p ≤ (k : ℕ) + 1 + d → 1 ≤ (k : ℕ) → G k = 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk h1
      exact hstep k h1 fun m hm => absurd m.2 (by rw [Fin.lt_iff_val_lt_val] at hm; omega)
    | succ d ih =>
      intro k hk h1
      exact hstep k h1 fun m hm => ih m (by rw [Fin.lt_iff_val_lt_val] at hm; omega)
          (by rw [Fin.lt_iff_val_lt_val] at hm; omega)
  refine ⟨G ⟨0, hp.out.pos⟩, hG _, ?_⟩
  rw [← hTG, term, Finset.sum_eq_single ⟨0, hp.out.pos⟩]
  · simp
  · intro m _ hm
    have h1 : 1 ≤ (m : ℕ) := by
      rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
      · exact absurd (Fin.ext h) hm
      · exact h
    rw [hall p m (by omega) h1, comp_zero, zero_mul]
  · simp

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TranslationInvariance
