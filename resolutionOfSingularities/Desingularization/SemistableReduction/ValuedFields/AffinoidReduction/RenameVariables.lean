import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RootPolyIntegrality
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientSequence
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity

section
variable {P : Type u} [NormedField P] {σ τ : Type} [Finite σ] (e : σ → τ)

noncomputable def reindex (f : MvPowerSeries σ P) : MvPowerSeries τ P := subst (fun s => (X (e s) : MvPowerSeries τ P)) f

lemma hasSubst_rename : HasSubst (fun s => (X (e s) : MvPowerSeries τ P)) :=
  hasSubst_of_constantCoeff_zero (fun s => constantCoeff_X _)

lemma prod_X_rename (d : σ →₀ ℕ) :
    (d.prod fun s k => (X (e s) : MvPowerSeries τ P) ^ k) = MvPowerSeries.monomial (Finsupp.mapDomain e d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

variable {e}

open Classical in
lemma coeff_rename_monomial (f : MvPowerSeries σ P) (J : τ →₀ ℕ) (d : σ →₀ ℕ) :
    coeff d f • coeff J (d.prod fun s k => (X (e s) : MvPowerSeries τ P) ^ k) =
      if Finsupp.mapDomain e d = J then coeff d f else 0 := by
  classical
  rw [prod_X_rename, coeff_monomial]; split_ifs <;> simp_all [eq_comm]

lemma coeff_rename_map (he : Function.Injective e) (f : MvPowerSeries σ P) (d : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e d) (reindex e f) = coeff d f := by
  classical
  unfold reindex
  rw [coeff_subst (hasSubst_rename e)]
  simp_rw [coeff_rename_monomial]
  rw [finsum_eq_single _ d]
  · rw [if_pos rfl]
  · intro d' hd; rw [if_neg]; intro h; exact hd (Finsupp.mapDomain_injective he h)

lemma coeff_rename_of_not_mem (f : MvPowerSeries σ P) (J : τ →₀ ℕ) (hJ : ∀ d, Finsupp.mapDomain e d ≠ J) :
    coeff J (reindex e f) = 0 := by
  classical
  unfold reindex
  rw [coeff_subst (hasSubst_rename e)]
  simp_rw [coeff_rename_monomial]
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro d; rw [if_neg (hJ d)]

lemma norm_coeff_rename_le (he : Function.Injective e) {f : MvPowerSeries σ P} (J : τ →₀ ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff J (reindex e f)‖ ≤ C := by
  by_cases h : ∃ d, Finsupp.mapDomain e d = J
  · obtain ⟨d, rfl⟩ := h; rw [coeff_rename_map he]; exact hf d
  · push Not at h; rw [coeff_rename_of_not_mem f J h, norm_zero]; exact hC

lemma hasBoundedCoeffs_rename (he : Function.Injective e) {f : MvPowerSeries σ P} (hf : IsBounded f) : IsBounded (reindex e f) :=
  ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f, fun J => norm_coeff_rename_le he J (supNorm_nonneg f) (fun d => norm_coeff_le_supNorm hf d)⟩

lemma supNorm_rename (he : Function.Injective e) {f : MvPowerSeries σ P} (hf : IsBounded f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (reindex e f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f :=
  le_antisymm (supNorm_le (supNorm_nonneg f) fun J => norm_coeff_rename_le he J (supNorm_nonneg f) (fun d => norm_coeff_le_supNorm hf d))
    (supNorm_le (supNorm_nonneg _) fun d => by rw [← coeff_rename_map he]; exact norm_coeff_le_supNorm (hasBoundedCoeffs_rename he hf) _)

lemma eval_rename (he : Function.Injective e) (x : τ → P) (f : MvPowerSeries σ P) :
    evalAt x (reindex e f) = evalAt (fun s => x (e s)) f := by
  classical
  unfold evalAt
  rw [← (Finsupp.mapDomain_injective he).tsum_eq]
  · congr 1; funext d
    rw [coeff_rename_map he, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  · intro J hJ
    by_contra h
    apply hJ
    simp only
    rw [coeff_rename_of_not_mem f J (fun d hd => h ⟨d, hd⟩), zero_mul]

lemma map_rename {Q : Type u} [NormedField Q] (φ : P →+* Q) (f : MvPowerSeries σ P) :
    map φ (reindex e f) = reindex e (map φ f) := by
  unfold reindex
  rw [map_subst (hasSubst_rename e)]
  simp [map_X]

end

section
variable {n : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma eval_zero (f : series n F) : evalAt (0 : Fin n → F) f = constantCoeff f := by
  classical
  unfold evalAt
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 hm)]
    · simp
    · simp [zero_pow hm]

theorem eval_frobenius (p e : ℕ) [Fact p.Prime] [CharP F p] {x : Fin n → F} (hx : IsInDomain x) {f : series n F}
    (hf : IsBounded f) :
    evalAt (fun m => x m ^ p ^ e) (map (iterateFrobenius F p e) f) = evalAt x f ^ p ^ e := by
  have hc : Continuous (iterateFrobenius F p e) := by
    have : (iterateFrobenius F p e : F → F) = fun y => y ^ p ^ e := funext fun y => iterateFrobenius_def p e y
    rw [this]; exact continuous_pow _
  unfold evalAt
  have hs : Summable (fun I : Fin n →₀ ℕ => coeff I f * I.prod fun m e => x m ^ e) := summable_eval hx hf
  rw [← iterateFrobenius_def p e, hs.map_tsum _ hc]
  congr 1; funext I
  rw [coeff_map, map_mul, map_finsuppProd]
  congr 1
  unfold Finsupp.prod
  apply Finset.prod_congr rfl
  intro m _
  simp only [map_pow, iterateFrobenius_def]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity
