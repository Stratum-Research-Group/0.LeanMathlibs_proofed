import Desingularization.SemistableReduction.TaylorPolydiscs.AutomorphismRecentering
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.Recentering

open Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
variable {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma comp_sum_of_isBounded (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {ι : Type*} (s : Finset ι)
    (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ i ∈ s, F i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (hF b) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hF i), ih]

lemma comp_pow_of_isBounded (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f ^ n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f ^ n := by
  induction n with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | succ n ih => rw [pow_succ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma comp_sub_of_isBounded (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

noncomputable def translateCoord (a : Fin j) (π : P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst (Pi.single a π)

lemma isAdmissible_translateCoord (a : Fin j) {π : P} (hπ : ‖π‖ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (translateCoord a π) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hπ.le fun m => by
    by_cases h : m = a
    · subst h; simp
    · simp [h]

lemma comp_translateCoord_X (a : Fin j) (π : P) (n : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (X n) = if n = a then C π + X a else X n := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, translateCoord, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst]
  by_cases h : n = a
  · subst h; simp
  · simp [h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma comp_translateCoord_artinSchreierSubst (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (n : Fin j) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (artinSchreierSubst p a π n) = artinSchreierSubst p a π n := by
  have hT := isAdmissible_translateCoord a hπ
  have h0 := norm_nonneg π
  by_cases h : n = a
  · subst h
    have := charP_mvPowerSeries (j := j) (P := P) p
    rw [artinSchreierSubst_self, comp_sub_of_isBounded hT h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _)),
      comp_pow_of_isBounded hT h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, comp_translateCoord_X n π n, if_pos rfl, add_pow_char,
      ← map_pow, ← pow_sub_one_mul hp.out.ne_zero π, map_mul]
    ring
  · rw [artinSchreierSubst_of_ne p π h, comp_translateCoord_X a π n, if_neg h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]

lemma C_add_X_pow_eq_sum_fin (a : Fin j) (π : P) {m : ℕ} (hm : m < p) :
    (C π + X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ m =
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

lemma comp_translateCoord_assembleComponents (a : Fin j) {π : P} (hπ : ‖π‖ < 1) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (assembleComponents p a (artinSchreierSubst p a π) G) = assembleComponents p a (artinSchreierSubst p a π) fun k =>
      ∑ m : Fin p, C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) * G m := by
  have hT := isAdmissible_translateCoord a hπ
  have h0 := norm_nonneg π
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hA' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ‖π‖ (artinSchreierSubst p a π) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA h0
  have hc : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g := fun g hg => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hT hA' h0 hπ hg]; congr 1; funext n; exact comp_translateCoord_artinSchreierSubst a hπ n
  have hbS : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g) := fun g hg =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA le_rfl zero_le_one hg
  unfold assembleComponents
  rw [comp_sum_of_isBounded hT h0 hπ _ _ (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hbS _ (hG m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _))]
  have e1 : ∀ m : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G m) * X a ^ (m : ℕ)) =
      ∑ k : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G m) * (C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) *
        X a ^ (k : ℕ)) := fun m => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hT h0 hπ (hbS _ (hG _)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _), hc _ (hG _),
      comp_pow_of_isBounded hT h0 hπ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a), comp_translateCoord_X a π a, if_pos rfl, C_add_X_pow_eq_sum_fin a π m.2, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun m _ => e1 m, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_sum hA _ _ (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hG m)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul]; ring

lemma eq_zero_of_C_mul_eq_zero {c : P} (hc : c ≠ 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : C c * g = 0) : g = 0 := by
  ext J
  have := congrArg (coeff J) h
  rw [coeff_C_mul, map_zero] at this
  rw [map_zero]
  exact (mul_eq_zero.1 this).resolve_left hc

theorem exists_eq_comp_artinSchreierSubst_of_comp_translateCoord_eq (a : Fin j) {π : P} (hπ0 : π ≠ 0) (hπ : ‖π‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hinv : Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translateCoord a π) f = f) : ∃ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) g := by
  obtain ⟨G, hG, hTG⟩ := exists_assembleComponents_eq (p := p) (a := a) hπ hf
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := admissible_zero_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  set H : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun k =>
    ∑ m : Fin p, C (((((m : ℕ).choose k : ℕ) : P)) * π ^ ((m : ℕ) - k)) * G m with hH
  have hHb : ∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H k) := fun k => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun m _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hG m)
  have heq : ∀ k, H k = G k := by
    have e : assembleComponents p a (artinSchreierSubst p a π) (H - G) = 0 := by
      rw [assembleComponents_sub hA hHb hG, hH, ← comp_translateCoord_assembleComponents a hπ hG, hTG, hinv, sub_self]
    intro k
    have := supNorm_le_supNorm_assembleComponents (a := a) hπ (G := H - G) (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hHb m) (hG m)) k
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at this
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hHb k) (hG k)) (le_antisymm this (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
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
      refine eq_zero_of_C_mul_eq_zero ?_ e
      refine mul_ne_zero ?_ hπ0
      intro hk0
      rw [CharP.cast_eq_zero_iff P p] at hk0
      exact absurd (Nat.le_of_dvd (by omega) hk0) (by omega)
    · intro m ⟨hm1, hm2⟩
      by_cases hlt : (m : ℕ) < (k1 : ℕ)
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, map_zero, zero_mul]
      · have : k < m := by
          rw [Fin.lt_iff_val_lt_val]
          have h1 : (m : ℕ) ≠ k1 := fun h => hm1 (Fin.ext h)
          have h2 : (m : ℕ) ≠ k := fun h => hm2 (Fin.ext h)
          simp only [hk1] at hlt h1; omega
        rw [hgt m this, mul_zero]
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
  rw [← hTG, assembleComponents, Finset.sum_eq_single ⟨0, hp.out.pos⟩]
  · simp
  · intro m _ hm
    have : 1 ≤ (m : ℕ) := by
      rcases Nat.eq_zero_or_pos (m : ℕ) with h | h
      · exact absurd (Fin.ext h) hm
      · exact h
    rw [hall p m (by omega) this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, zero_mul]
  · simp

end
end Desingularization.SemistableReduction.UniversalPolydiscs.Recentering
