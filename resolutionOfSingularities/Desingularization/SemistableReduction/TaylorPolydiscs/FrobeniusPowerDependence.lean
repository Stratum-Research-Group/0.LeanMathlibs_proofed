import Desingularization.SemistableReduction.TaylorPolydiscs.RecenteredFiberSystem
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity

section
variable {σ : Type} {R : Type u} [CommRing R]

lemma coeff_pow_expChar_pow_eq_zero (p : ℕ) [ExpChar R p] (G : MvPowerSeries σ R) (N : ℕ)
    {K : σ →₀ ℕ} {i : σ} (h : ¬ p ^ N ∣ K i) : coeff K (G ^ p ^ N) = 0 := by
  rw [← map_iterateFrobenius_expand p (expChar_ne_zero R p) G N, coeff_map,
    coeff_expand_of_not_dvd _ _ _ h, map_zero]

lemma dependsOnlyOn_mul {S : Set σ} {f g : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset S g) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (f * g) := by
  classical
  intro K hK m hm
  rw [coeff_mul] at hK
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hK
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hKm : K m ≠ 0 := Finsupp.mem_support_iff.1 hm
  by_cases h1 : x.1 m = 0
  · have h2 : x.2 m ≠ 0 := by
      intro h2; apply hKm; rw [← hx, Finsupp.add_apply, h1, h2]
    exact hg x.2 (right_ne_zero_of_mul hne) m (Finsupp.mem_support_iff.2 h2)
  · exact hf x.1 (left_ne_zero_of_mul hne) m (Finsupp.mem_support_iff.2 h1)

lemma dependsOnlyOn_add {S : Set σ} {f g : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (hg : Desingularization.NonarchimedeanAnalysis.VarsSubset S g) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (f + g) := by
  intro K hK m hm
  rw [map_add] at hK
  by_cases h : coeff K f = 0
  · rw [h, zero_add] at hK; exact hg K hK m hm
  · exact hf K h m hm

lemma dependsOnlyOn_C {S : Set σ} (c : R) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (C c : MvPowerSeries σ R) := by
  classical
  intro K hK m hm
  rw [coeff_C] at hK
  split_ifs at hK with h
  · subst h; simp at hm
  · exact absurd rfl hK

lemma dependsOnlyOn_one {S : Set σ} : Desingularization.NonarchimedeanAnalysis.VarsSubset S (1 : MvPowerSeries σ R) := by
  simpa using dependsOnlyOn_C (σ := σ) (S := S) (1 : R)

lemma dependsOnlyOn_X {S : Set σ} {m : σ} (hm : m ∈ S) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (X m : MvPowerSeries σ R) := by
  classical
  intro K hK m' hm'
  rw [coeff_X] at hK
  split_ifs at hK with h
  · subst h
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hm'
    split_ifs at hm' with h'
    · rw [← h']; exact hm
    · exact absurd rfl hm'
  · exact absurd rfl hK

lemma dependsOnlyOn_pow {S : Set σ} {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset S f) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.VarsSubset S (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact dependsOnlyOn_one
  | succ n ih => rw [pow_succ]; exact dependsOnlyOn_mul ih hf

lemma dependsOnlyOn_prod {S : Set σ} {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ R)
    (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.VarsSubset S (f i)) : Desingularization.NonarchimedeanAnalysis.VarsSubset S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact dependsOnlyOn_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact dependsOnlyOn_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma dependsOnlyOn_of_forall_sum_mul_pow_expChar_pow (p : ℕ) [ExpChar R p] (hp : 2 ≤ p) {S : Set σ} (F : MvPowerSeries σ R)
    (h : ∀ N : ℕ, ∃ (ι : Type) (s : Finset ι) (A G : ι → MvPowerSeries σ R),
      (∀ i, Desingularization.NonarchimedeanAnalysis.VarsSubset S (A i)) ∧ F = ∑ i ∈ s, A i * G i ^ p ^ N) : Desingularization.NonarchimedeanAnalysis.VarsSubset S F := by
  classical
  intro K hK m hm
  by_contra hmS
  have hKm : K m ≠ 0 := Finsupp.mem_support_iff.1 hm
  obtain ⟨ι, s, A, G, hA, hF⟩ := h (K m)
  apply hK
  rw [hF, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h1 : x.1 m = 0
  · have h2 : x.2 m = K m := by rw [← hx, Finsupp.add_apply, h1, zero_add]
    have hlt : K m < p ^ K m := Nat.lt_pow_self (by omega)
    rw [coeff_pow_expChar_pow_eq_zero p (G i) (K m) (i := m) (by
      rw [h2]; intro hd; exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hKm) hd) (by omega)),
      mul_zero]
  · have : coeff x.1 (A i) = 0 := by
      by_contra hne; exact hmS (hA i x.1 hne m (Finsupp.mem_support_iff.2 h1))
    rw [this, zero_mul]

end


section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def expVectorOfFin {q : ℕ} (I : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (I l : ℕ)

lemma expVectorOfFin_apply {q : ℕ} (I : σ → Fin q) (l : σ) : expVectorOfFin I l = I l := rfl

lemma prod_finset_X_pow_eq_monomial (n : σ → ℕ) (s : Finset σ) :
    (∏ l ∈ s, (X l : MvPowerSeries σ P) ^ n l) = monomial (∑ l ∈ s, Finsupp.single l (n l)) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, one_mul]

lemma prod_X_pow_eq_monomial (n : σ → ℕ) :
    (∏ l, (X l : MvPowerSeries σ P) ^ n l) = monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
  have h : (∑ l, Finsupp.single l (n l)) = Finsupp.equivFunOnFinite.symm n := by
    ext l; rw [Finsupp.finsetSum_apply]; simp [Finsupp.single_apply]
  rw [prod_finset_X_pow_eq_monomial, h]

theorem exists_sum_X_pow_mul_pow_expChar_pow [IsAlgClosed P] (p : ℕ) [ExpChar P p] (N : ℕ) {f : MvPowerSeries σ P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ c : (σ → Fin (p ^ N)) → MvPowerSeries σ P, (∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c I)) ∧
      f = ∑ I, (∏ l, X l ^ (I l : ℕ)) * c I ^ p ^ N := by
  have hp0 : p ≠ 0 := expChar_ne_zero P p
  have hq : 0 < p ^ N := pow_pos (Nat.pos_of_ne_zero hp0) N
  choose r hr using fun x : P => IsAlgClosed.exists_pow_nat_eq x hq
  obtain ⟨C0, hC0⟩ := hf
  let c : (σ → Fin (p ^ N)) → MvPowerSeries σ P := fun I K => r (coeff (expVectorOfFin I + p ^ N • K) f)
  have hnr : ∀ x, ‖r x‖ ≤ max 1 ‖x‖ := by
    intro x
    by_contra hlt
    push Not at hlt
    have h1 : 1 < ‖r x‖ := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : ‖r x‖ ≤ ‖r x‖ ^ (p ^ N) := le_self_pow₀ h1.le hq.ne'
    rw [← norm_pow, hr] at h2
    linarith [le_max_right 1 ‖x‖]
  refine ⟨c, fun I => ⟨max 1 C0, fun K => (hnr _).trans (max_le_max le_rfl (hC0 _))⟩, ?_⟩
  have hcq : ∀ I J, coeff J (c I ^ p ^ N) =
      if ∀ l, p ^ N ∣ J l then coeff (expVectorOfFin I + J) f else 0 := by
    intro I J
    rw [← map_iterateFrobenius_expand p hp0 (c I) N, coeff_map]
    split_ifs with hJ
    · let K : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => J l / p ^ N
      have hK : J = p ^ N • K := by
        ext l; simp [K, Nat.mul_div_cancel' (hJ l)]
      rw [hK, coeff_expand_smul, iterateFrobenius_def]
      exact hr _
    · push Not at hJ
      obtain ⟨l, hl⟩ := hJ
      rw [coeff_expand_of_not_dvd _ _ _ hl, map_zero]
  ext J
  rw [map_sum]
  simp_rw [prod_X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  let I₀ : σ → Fin (p ^ N) := fun l => ⟨J l % p ^ N, Nat.mod_lt _ hq⟩
  have hle : expVectorOfFin I₀ ≤ J := fun l => Nat.mod_le _ _
  rw [Finset.sum_eq_single I₀]
  · show coeff J f = if expVectorOfFin I₀ ≤ J then coeff (J - expVectorOfFin I₀) (c I₀ ^ p ^ N) else 0
    rw [if_pos hle, hcq, if_pos (fun l => by
      rw [Finsupp.tsub_apply]; exact Nat.dvd_sub_mod _), add_tsub_cancel_of_le hle]
  · intro I _ hI
    show (if expVectorOfFin I ≤ J then coeff (J - expVectorOfFin I) (c I ^ p ^ N) else 0) = 0
    split_ifs with h1
    · rw [hcq, if_neg]
      intro hd
      apply hI
      funext l
      apply Fin.ext
      have h2 := hd l
      rw [Finsupp.tsub_apply] at h2
      obtain ⟨t, ht⟩ := h2
      have h3 : J l = I l + p ^ N * t := by
        have := h1 l; rw [expVectorOfFin_apply] at this ht; omega
      show (I l : ℕ) = J l % p ^ N
      rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (I l).2]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end

end Desingularization.SemistableReduction.UniversalPolydiscs.FiberHomogeneity
