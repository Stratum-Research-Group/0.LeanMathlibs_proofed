import Desingularization.LogResolution.ContractionFlows.PowerSeriesEvaluation
open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_le_one_of_eval_eq_zero {Q : Polynomial P} (hlead : ‖Q.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖Q.coeff j‖ ≤ 1) {t : P} (ht : Q.eval t = 0) : ‖t‖ ≤ 1 := by
  by_contra h
  push Not at h
  rw [eval_eq_sum_range, Finset.sum_range_succ] at ht
  have htop : ‖Q.coeff Q.natDegree * t ^ Q.natDegree‖ = ‖t‖ ^ Q.natDegree := by
    rw [norm_mul, norm_pow, show Q.coeff Q.natDegree = Q.leadingCoeff from rfl, hlead, one_mul]
  rcases Nat.eq_zero_or_pos Q.natDegree with he0 | he0
  · rw [he0] at ht htop
    simp only [Finset.sum_range_zero, pow_zero, mul_one, zero_add] at ht htop
    rw [ht, norm_zero] at htop; exact zero_ne_one htop
  · have hlow : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * t ^ i‖ < ‖t‖ ^ Q.natDegree := by
      refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (by positivity : (0 : ℝ) ≤ ‖t‖ ^ (Q.natDegree - 1)) fun i hi => ?_) ?_
      · rw [Finset.mem_range] at hi
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_left (by positivity) (hc i)).trans
          (pow_le_pow_right₀ h.le (by omega))
      · exact pow_lt_pow_right₀ h (by omega)
    have hlt : ‖∑ i ∈ Finset.range Q.natDegree, Q.coeff i * t ^ i‖ <
        ‖Q.coeff Q.natDegree * t ^ Q.natDegree‖ := by rw [htop]; exact hlow
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt hlt)
    rw [ht, norm_zero, max_eq_right hlt.le, htop] at this
    exact absurd this.symm (by positivity)

lemma one_le_norm_prod_sub (s : P) (m : Multiset P) (h : ∀ α ∈ m, 1 ≤ ‖s - α‖) :
    1 ≤ ‖(m.map (s - ·)).prod‖ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self _ _))
      (ih fun α hα => h α (Multiset.mem_cons_of_mem hα))

lemma exists_lt_forall_le_of_forall_lt (T : Finset ℕ) (f : ℕ → ℝ) (M : ℝ) (h : ∀ n ∈ T, f n < M) :
    ∃ M', M' < M ∧ ∀ n ∈ T, f n ≤ M' := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨M - 1, by linarith, fun n hn => absurd hn (Finset.notMem_empty n)⟩
  | insert a T ha ih =>
    obtain ⟨M1, hM1, hM1T⟩ := ih fun n hn => h n (Finset.mem_insert_of_mem hn)
    refine ⟨max M1 (f a), max_lt hM1 (h a (Finset.mem_insert_self _ _)), fun n hn => ?_⟩
    rcases Finset.mem_insert.1 hn with rfl | hn
    · exact le_max_right _ _
    · exact (hM1T n hn).trans (le_max_left _ _)

variable [CompleteSpace P] [IsAlgClosed P]

theorem eq_zero_of_evalPowerSeries_eq_zero_of_infinite {S : Set P} (hS : S.Infinite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖) {V : PowerSeries P} (hV : CoeffTendstoZero V)
    {Bad : Set P} (hBad : Bad.Finite) (hz : ∀ s ∈ S, s ∉ Bad → evalPowerSeries s V = 0) : V = 0 := by
  classical
  by_contra hne
  obtain ⟨n0, hn0⟩ : ∃ n, PowerSeries.coeff n V ≠ 0 := by
    by_contra h; push Not at h; exact hne (PowerSeries.ext fun n => by simp [h n])
  have hn0p : 0 < ‖PowerSeries.coeff n0 V‖ := norm_pos_iff.2 hn0
  set Af := (finite_setOf_le_norm_coeff_of_coeffTendstoZero hV hn0p).toFinset with hAf
  have hn0A : n0 ∈ Af := by simp [hAf]
  obtain ⟨nM, hnMA, hnM⟩ := Af.exists_max_image (fun n => ‖PowerSeries.coeff n V‖) ⟨n0, hn0A⟩
  set M := ‖PowerSeries.coeff nM V‖ with hMdef
  have hMax : ∀ n, ‖PowerSeries.coeff n V‖ ≤ M := fun n => by
    by_cases hn : n ∈ Af
    · exact hnM n hn
    · simp only [hAf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hn
      exact hn.le.trans (hnM n0 hn0A)
  have hM0 : 0 < M := lt_of_lt_of_le hn0p (hnM n0 hn0A)
  set Af2 := Af.filter fun n => ‖PowerSeries.coeff n V‖ = M with hAf2
  have hnM2 : nM ∈ Af2 := by simp [hAf2, hnMA, hMdef]
  set N := Af2.max' ⟨nM, hnM2⟩ with hNdef
  have hN2 : N ∈ Af2 := Af2.max'_mem _
  have hCoeffNormEq : ‖PowerSeries.coeff N V‖ = M := (Finset.mem_filter.1 hN2).2
  have hgt : ∀ n, N < n → ‖PowerSeries.coeff n V‖ < M := fun n hn => by
    rcases lt_or_eq_of_le (hMax n) with h | h
    · exact h
    · exfalso
      have hnA : n ∈ Af := by
        simp only [hAf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; rw [h]; exact hnM n0 hn0A
      have : n ∈ Af2 := Finset.mem_filter.2 ⟨hnA, h⟩
      exact absurd (Af2.le_max' n this) (not_le.2 hn)
  set T := ((finite_setOf_le_norm_coeff_of_coeffTendstoZero hV (half_pos hM0)).toFinset).filter (N < ·) with hT
  obtain ⟨M1, hM1, hM1T⟩ := exists_lt_forall_le_of_forall_lt T (fun n => ‖PowerSeries.coeff n V‖) M fun n hn =>
    hgt n (Finset.mem_filter.1 hn).2
  set M' := max M1 (M / 2) with hM'
  have hM'M : M' < M := max_lt hM1 (half_lt_self hM0)
  have hM'0 : 0 ≤ M' := le_trans (by positivity) (le_max_right _ _)
  have htail : ∀ n, N < n → ‖PowerSeries.coeff n V‖ ≤ M' := fun n hn => by
    by_cases h : M / 2 ≤ ‖PowerSeries.coeff n V‖
    · exact (hM1T n (Finset.mem_filter.2 ⟨by simpa using h, hn⟩)).trans (le_max_left _ _)
    · exact (not_le.1 h).le.trans (le_max_right _ _)
  set Vt : Polynomial P := PowerSeries.trunc (N + 1) V with hVt
  have hcVt : ∀ n, Vt.coeff n = if n < N + 1 then PowerSeries.coeff n V else 0 := fun n =>
    PowerSeries.coeff_trunc _ _ _
  have hdeg : Vt.natDegree = N := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]; intro n hn
      rw [hcVt, if_neg (by exact_mod_cast (not_lt.2 (Nat.succ_le_of_lt (by exact_mod_cast hn))))]
    · rw [hcVt, if_pos (Nat.lt_succ_self N)]; exact norm_pos_iff.1 (hCoeffNormEq ▸ hM0)
  have hlead : ‖Vt.leadingCoeff‖ = M := by
    rw [leadingCoeff, hdeg, hcVt, if_pos (Nat.lt_succ_self N), hCoeffNormEq]
  set Tl : PowerSeries P := V - (Vt : PowerSeries P) with hTl
  have hcTl : ∀ n, ‖PowerSeries.coeff n Tl‖ ≤ M' := fun n => by
    rw [hTl, map_sub, Polynomial.coeff_coe, hcVt]
    split_ifs with h
    · simp [hM'0]
    · rw [sub_zero]; exact htail n (by omega)
  set Bad2 : Set P := ⋃ α ∈ (Vt.roots.toFinset : Set P), {s | s ∈ S ∧ ‖s - α‖ < 1} with hBad2
  have hBad2f : Bad2.Finite := by
    refine Set.Finite.biUnion (Vt.roots.toFinset.finite_toSet) fun α _ => ?_
    refine Set.Subsingleton.finite fun s hs s' hs' => ?_
    by_contra hss
    have := hSd s hs.1 s' hs'.1 hss
    have h2 : ‖s - s'‖ < 1 := by
      have e : s - s' = (s - α) + (α - s') := by ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hs.2 (by rw [norm_sub_rev]; exact hs'.2))
    linarith
  obtain ⟨s, hsS, hsB⟩ := (hS.sdiff (hBad.union hBad2f)).nonempty
  rw [Set.mem_union, not_or] at hsB
  have hs0 := hz s hsS hsB.1
  have hroots : ∀ α ∈ Vt.roots, 1 ≤ ‖s - α‖ := fun α hα => by
    by_contra h
    exact hsB.2 (Set.mem_biUnion (x := α) (by simpa using hα) ⟨hsS, not_le.1 h⟩)
  have hpoly : M ≤ ‖Vt.eval s‖ := by
    rw [(IsAlgClosed.splits Vt).eval_eq_prod_roots, norm_mul, hlead]
    exact le_mul_of_one_le_right hM0.le (one_le_norm_prod_sub s _ hroots)
  have hsplit : V = (Vt : PowerSeries P) + Tl := by rw [hTl]; ring
  have hev : evalPowerSeries s V = Vt.eval s + evalPowerSeries s Tl := by
    have := evalPowerSeries_add (coeffTendstoZero_coe Vt) (coeffTendstoZero_sub hV (coeffTendstoZero_coe Vt)) (hS1 s hsS)
    rw [add_sub_cancel, evalPowerSeries_coe] at this; exact this
  have hTs : ‖evalPowerSeries s Tl‖ < ‖Vt.eval s‖ := lt_of_le_of_lt (norm_evalPowerSeries_le hM'0 hcTl (hS1 s hsS))
    (lt_of_lt_of_le hM'M hpoly)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hTs)
  rw [← hev, hs0, norm_zero, max_eq_left hTs.le] at this
  linarith

end

section
variable {P : Type u} [Field P] [IsAlgClosed P] [DecidableEq P]

lemma nodup_roots_sub_C {F : Polynomial P} (hF : 0 < F.natDegree) (hF' : derivative F ≠ 0) {b : P}
    (hb : b ∉ (derivative F).roots.map F.eval) : (F - Polynomial.C b).roots.Nodup := by
  classical
  have hne : F - Polynomial.C b ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C, natDegree_zero] at this; omega
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).1 h
  rw [derivative_sub, derivative_C, sub_zero] at h2
  apply hb
  rw [Multiset.mem_map]
  refine ⟨a, (mem_roots hF').2 h2, ?_⟩
  have := h1; rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at this; exact this

lemma card_roots_toFinset_sub_C_eq_natDegree {F : Polynomial P} (hF : 0 < F.natDegree) (hF' : derivative F ≠ 0) {b : P}
    (hb : b ∉ (derivative F).roots.map F.eval) : (F - Polynomial.C b).roots.toFinset.card = F.natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_roots_sub_C hF hF' hb), IsAlgClosed.card_roots_eq_natDegree,
    natDegree_sub_C]

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
