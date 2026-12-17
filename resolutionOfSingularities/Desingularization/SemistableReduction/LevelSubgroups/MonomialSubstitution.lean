import Desingularization.SemistableReduction.LevelSubgroups.OrthogonalBasisNormBounds
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma supp_pow_sub_pow {D : ℕ} {a b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hab : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (D + 1) (a - b)) (ha : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 a)
    (hb : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 b) : ∀ k : ℕ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (D + k) (a ^ k - b ^ k)
  | 0 => by simp only [pow_zero, sub_self]; exact fun _ _ => by simp
  | k + 1 => by
    have e : a ^ (k + 1) - b ^ (k + 1) = (a ^ k - b ^ k) * a + b ^ k * (a - b) := by ring
    rw [e]
    have h1 := (supp_pow_sub_pow hab ha hb k).mul ha
    have h2 := (hb.pow k).mul hab
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add (fun J hJ => h1 J (by omega)) (fun J hJ => h2 J (by simp at hJ ⊢; omega))

lemma supp_prod_pow_sub_prod_X_pow {D : ℕ} {ρ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (ρ m) = 0)
    (he : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (D + 1) (ρ m - X m)) (I : Fin j → ℕ) (s : Finset (Fin j)) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (D + ∑ m ∈ s, I m) (∏ m ∈ s, ρ m ^ I m - ∏ m ∈ s, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ I m) := by
  classical
  have h1 : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 (ρ m) := fun m J hJ => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    subst hJ; simpa using h0 m
  have hX : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m J hJ => by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    subst hJ; rw [coeff_X, if_neg]; exact fun h => by simpa using congrArg (fun f => f m) h
  have hprodS : ∀ (s : Finset (Fin j)) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 (τ m)) →
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (∑ m ∈ s, I m) (∏ m ∈ s, τ m ^ I m) := by
    intro s τ hτ
    induction s using Finset.induction_on with
    | empty => simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have := ((hτ a).pow (I a)).mul ih
      simpa using this
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sub_self]; exact fun _ _ => by simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have e : ρ a ^ I a * ∏ m ∈ s, ρ m ^ I m - (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ I a * ∏ m ∈ s, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ I m =
        (ρ a ^ I a - (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ I a) * ∏ m ∈ s, ρ m ^ I m +
          (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ I a * (∏ m ∈ s, ρ m ^ I m - ∏ m ∈ s, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ I m) := by ring
    rw [e]
    have k1 := (supp_pow_sub_pow (he a) (h1 a) (hX a) (I a)).mul (hprodS s ρ h1)
    have k2 := ((hX a).pow (I a)).mul ih
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.add (fun J hJ => k1 J (by omega)) (fun J hJ => k2 J (by simp at hJ ⊢; omega))

lemma monoS_eq_prod_pow (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ I = ∏ m, τ m ^ I m := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst
  exact Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

lemma degree_eq_sum_apply (I : Fin j →₀ ℕ) : I.degree = ∑ m, I m := by
  rw [Finsupp.degree]
  exact Finset.sum_subset (Finset.subset_univ _) (fun m _ hm => by simpa using hm)

lemma supp_monoS_sub_monoS_X {D : ℕ} {ρ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (ρ m) = 0)
    (he : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (D + 1) (ρ m - X m)) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (D + I.degree) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ρ I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) := by
  rw [monoS_eq_prod_pow, monoS_eq_prod_pow, degree_eq_sum_apply]
  exact supp_prod_pow_sub_prod_X_pow h0 he I Finset.univ

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeff_cmp_eq_finset_sum {ρ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (ρ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (J : Fin j →₀ ℕ) :
    coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp ρ f) = ∑ I ∈ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).toFinset,
      coeff I f * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ρ I) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  refine tsum_eq_sum (fun I hI => ?_)
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 I J hI, mul_zero]

lemma exists_eq_single_of_degree_eq_one {I : Fin j →₀ ℕ} (h : I.degree = 1) : ∃ b, I = Finsupp.single b 1 := by
  classical
  rw [degree_eq_sum_apply] at h
  obtain ⟨b, hb⟩ : ∃ b, I b ≠ 0 := by
    by_contra hc; push_neg at hc; simp [hc] at h
  have hle : I b ≤ 1 := h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have hrest : ∑ m ∈ Finset.univ.erase b, I m = 0 := by
    have := Finset.add_sum_erase Finset.univ (fun m => I m) (Finset.mem_univ b)
    omega
  refine ⟨b, Finsupp.ext fun m => ?_⟩
  by_cases hm : m = b
  · subst hm; simp; omega
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    exact (Finset.sum_eq_zero_iff.1 hrest) m (Finset.mem_erase.2 ⟨hm, Finset.mem_univ _⟩)

lemma monoS_single_one (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (b : Fin j) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single b 1) = τ b := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst; simp

theorem eq_X_of_cmp_eq_self_of_det_ne_zero {ρ β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (ρ m) = 0)
    (hfix : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp ρ (β m) = β m)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0) :
    ∀ m, ρ m = X m := by
  classical
  by_contra hne
  push_neg at hne
  have hex : ∃ D, ∃ m, ∃ J : Fin j →₀ ℕ, J.degree = D ∧ coeff J (ρ m - X m) ≠ 0 := by
    obtain ⟨m, hm⟩ := hne
    obtain ⟨J, hJ⟩ : ∃ J, coeff J (ρ m - X m) ≠ 0 := by
      by_contra h; push_neg at h; exact hm (sub_eq_zero.1 (MvPowerSeries.ext h))
    exact ⟨_, m, J, rfl, hJ⟩
  obtain ⟨m₀, J₀, hJ₀, hc₀⟩ := Nat.find_spec hex
  have hmin : ∀ m (J : Fin j →₀ ℕ), J.degree < Nat.find hex → coeff J (ρ m - X m) = 0 :=
    fun m J hJ => by
      by_contra h; exact Nat.find_min hex hJ ⟨m, J, rfl, h⟩
  have hD : Nat.find hex ≠ 0 := by
    intro hD0; rw [hD0, Finsupp.degree_eq_zero_iff] at hJ₀; subst hJ₀
    apply hc₀
    simp [h0 m₀]
  obtain ⟨D', hD'⟩ : ∃ D', Nat.find hex = D' + 1 := ⟨Nat.find hex - 1, by omega⟩
  have he : ∀ m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (D' + 1) (ρ m - X m) := fun m J hJ => hmin m J (by omega)
  have hX0 : ∀ m, constantCoeff ((fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) m) = 0 := fun m => constantCoeff_X m
  set s := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J₀.degree).toFinset
  have hsum : ∀ a, ∑ I ∈ s, coeff I (β a) * coeff J₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst ρ I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (fun m => X m) I) =
      ∑ b, coeff (Finsupp.single b 1) (β a) * coeff J₀ (ρ b - X b) := by
    intro a
    have himg : Finset.univ.image (fun b : Fin j => Finsupp.single b 1) ⊆ s := by
      intro I hI
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hI
      simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      rw [hJ₀, hD']; simp
    rw [← Finset.sum_subset himg, Finset.sum_image]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [monoS_single_one, monoS_single_one]
    · intro b _ b' _ h; exact Finsupp.single_left_injective one_ne_zero h
    · intro I hIs hIn
      have hdeg : I.degree ≠ 1 := fun h1 => by
        obtain ⟨b, rfl⟩ := exists_eq_single_of_degree_eq_one h1
        exact hIn (Finset.mem_image.2 ⟨b, Finset.mem_univ _, rfl⟩)
      rcases Nat.lt_or_ge I.degree 1 with hlt | hge
      · rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hlt; subst hlt
        simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
      · rw [supp_monoS_sub_monoS_X h0 he I J₀ (by omega), mul_zero]
  have key : ∀ a, ∑ b, coeff (Finsupp.single b 1) (β a) * coeff J₀ (ρ b - X b) = 0 := by
    intro a
    rw [← hsum a]
    have h1 := congrArg (coeff J₀) (hfix a)
    have h2 := congrArg (coeff J₀) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self (β a))
    rw [coeff_cmp_eq_finset_sum h0] at h1
    rw [coeff_cmp_eq_finset_sum hX0] at h2
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [h1, h2, sub_self]
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hdet (v := fun b => coeff J₀ (ρ b - X b))
    (funext fun a => by simpa [Matrix.mulVec, dotProduct] using key a)
  exact hc₀ (congrFun hv m₀)

end
end Desingularization.SemistableReduction.AnalyticFrames.AdmissibleAutomorphismAction
