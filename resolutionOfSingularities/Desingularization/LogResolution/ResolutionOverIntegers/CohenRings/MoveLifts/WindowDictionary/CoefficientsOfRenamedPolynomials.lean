import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusMixedPresentationCommutation
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CommutesWithBall

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ResidueFieldGaussNorm

section
variable {K : Type*} [CommRing K] {σ σ' : Type}

lemma coeff_rename_embInl_mul_rename_embInr (P : MvPowerSeries σ K) (Q : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (rename (embInl σ σ') P * rename (embInr σ σ') Q) = coeff (splitMonomial d).1 P * coeff (splitMonomial d).2 Q := by
  classical
  rw [coeff_mul, sum_antidiagonal_eq_sum_antidiagonal_splitMonomial d (fun a b => coeff a (rename (embInl σ σ') P) * coeff b (rename (embInr σ σ') Q))]
  simp only [coeff_rename_embInl, coeff_rename_embInr, splitMonomial_sumFinsuppEquivProdFinsupp_symm]
  rw [Finset.sum_eq_single ((splitMonomial d).1, 0)]
  · rw [Finset.sum_eq_single (0, (splitMonomial d).2)]
    · simp
    · rintro ⟨b1, b2⟩ hb hne
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hb
      by_cases h1 : b1 = 0
      · subst h1; simp at hb; exact (hne (by subst hb; rfl)).elim
      · simp [h1]
    · intro h; exact absurd (by simp) h
  · rintro ⟨a1, a2⟩ ha hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    by_cases h2 : a2 = 0
    · subst h2; simp at ha; exact (hne (by subst ha; rfl)).elim
    · apply Finset.sum_eq_zero
      intro b _
      simp [h2]
  · intro h; exact absurd (by simp) h

lemma coeff_mul_rename_embInl [DecidableEq σ] [DecidableEq σ'] (H : MvPowerSeries (σ ⊕ σ') K) (P : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (H * rename (embInl σ σ') P) = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (splitMonomial d).1,
      coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a.1, (splitMonomial d).2)) H * coeff a.2 P := by
  rw [coeff_mul, sum_antidiagonal_eq_sum_antidiagonal_splitMonomial d (fun a b => coeff a H * coeff b (rename (embInl σ σ') P))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp only [coeff_rename_embInl, splitMonomial_sumFinsuppEquivProdFinsupp_symm]
  rw [Finset.sum_eq_single ((splitMonomial d).2, 0)]
  · simp
  · rintro ⟨b1, b2⟩ hb hne
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    by_cases h2 : b2 = 0
    · subst h2; simp at hb; exact (hne (by subst hb; rfl)).elim
    · simp [h2]
  · intro h; exact absurd (by simp) h

lemma prod_pow_rename_embInl_mul_X (V : σ' → MvPowerSeries σ K) (m : σ' →₀ ℕ) :
    (m.prod fun s e => (rename (embInl σ σ') (V s) * X (Sum.inr s)) ^ e) =
      rename (embInl σ σ') (m.prod fun s e => V s ^ e) * rename (embInr σ σ') (monomial m 1) := by
  rw [monomial_eq', map_one, one_mul, map_finsuppProd, map_finsuppProd, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr (fun s _ => ?_)
  rw [map_pow, map_pow, rename_X, mul_pow]
  rfl

lemma coeff_subst_rename_embInl_mul_X [Finite σ'] (V : σ' → MvPowerSeries σ K) (F : MvPowerSeries σ' K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (subst (fun s => rename (embInl σ σ') (V s) * X (Sum.inr s)) F) =
      coeff (splitMonomial d).2 F * coeff (splitMonomial d).1 ((splitMonomial d).2.prod fun s e => V s ^ e) := by
  classical
  have ha : HasSubst (fun s => rename (embInl σ σ') (V s) * (X (Sum.inr s) : MvPowerSeries (σ ⊕ σ') K)) :=
    hasSubst_of_constantCoeff_zero (fun s => by simp)
  rw [coeff_subst ha, finsum_eq_single _ (splitMonomial d).2]
  · rw [prod_pow_rename_embInl_mul_X, coeff_rename_embInl_mul_rename_embInr, coeff_monomial, if_pos rfl, mul_one, smul_eq_mul]
  · intro m hm
    rw [prod_pow_rename_embInl_mul_X, coeff_rename_embInl_mul_rename_embInr, coeff_monomial, if_neg (Ne.symm hm), mul_zero, smul_zero]

lemma coeff_subst_rename_embInl_mul_X_mul_rename [Finite σ'] [DecidableEq σ] [DecidableEq σ'] (V : σ' → MvPowerSeries σ K) (F : MvPowerSeries σ' K)
    (P : MvPowerSeries σ K) (d : (σ ⊕ σ') →₀ ℕ) :
    coeff d (subst (fun s => rename (embInl σ σ') (V s) * X (Sum.inr s)) F * rename (embInl σ σ') P) =
      coeff (splitMonomial d).2 F * coeff (splitMonomial d).1 (((splitMonomial d).2.prod fun s e => V s ^ e) * P) := by
  rw [coeff_mul_rename_embInl, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [coeff_subst_rename_embInl_mul_X, splitMonomial_sumFinsuppEquivProdFinsupp_symm, mul_assoc]

end

end ResidueFieldGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
