import Desingularization.LogResolution.OrthonormalFrames.AutomorphismFixingOrigin
import Desingularization.LogResolution.AdditivePolynomials.BaseFiberDecomposition
open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.RenameVariables

section
variable {P : Type u} [NormedField P] {σ τ : Type} [Finite σ] (e : σ → τ)

noncomputable def rename (f : MvPowerSeries σ P) : MvPowerSeries τ P := subst (fun s => (X (e s) : MvPowerSeries τ P)) f

lemma hasSubst_X_comp : HasSubst (fun s => (X (e s) : MvPowerSeries τ P)) :=
  hasSubst_of_constantCoeff_zero (fun s => constantCoeff_X _)

lemma prod_X_comp_pow_eq_monomial (d : σ →₀ ℕ) :
    (d.prod fun s k => (X (e s) : MvPowerSeries τ P) ^ k) = monomial (Finsupp.mapDomain e d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

variable {e}

open Classical in
lemma coeff_smul_coeff_prod_X_pow_eq_ite (f : MvPowerSeries σ P) (J : τ →₀ ℕ) (d : σ →₀ ℕ) :
    coeff d f • coeff J (d.prod fun s k => (X (e s) : MvPowerSeries τ P) ^ k) =
      if Finsupp.mapDomain e d = J then coeff d f else 0 := by
  classical
  rw [prod_X_comp_pow_eq_monomial, coeff_monomial]; split_ifs <;> simp_all [eq_comm]

lemma coeff_rename_mapDomain (he : Function.Injective e) (f : MvPowerSeries σ P) (d : σ →₀ ℕ) :
    coeff (Finsupp.mapDomain e d) (rename e f) = coeff d f := by
  classical
  unfold rename
  rw [coeff_subst (hasSubst_X_comp e)]
  simp_rw [coeff_smul_coeff_prod_X_pow_eq_ite]
  rw [finsum_eq_single _ d]
  · rw [if_pos rfl]
  · intro d' hd; rw [if_neg]; intro h; exact hd (Finsupp.mapDomain_injective he h)

lemma coeff_rename_eq_zero_of_forall_ne (f : MvPowerSeries σ P) (J : τ →₀ ℕ) (hJ : ∀ d, Finsupp.mapDomain e d ≠ J) :
    coeff J (rename e f) = 0 := by
  classical
  unfold rename
  rw [coeff_subst (hasSubst_X_comp e)]
  simp_rw [coeff_smul_coeff_prod_X_pow_eq_ite]
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro d; rw [if_neg (hJ d)]

lemma norm_coeff_rename_le (he : Function.Injective e) {f : MvPowerSeries σ P} (J : τ →₀ ℕ) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ d, ‖coeff d f‖ ≤ C) : ‖coeff J (rename e f)‖ ≤ C := by
  by_cases h : ∃ d, Finsupp.mapDomain e d = J
  · obtain ⟨d, rfl⟩ := h; rw [coeff_rename_mapDomain he]; exact hf d
  · push Not at h; rw [coeff_rename_eq_zero_of_forall_ne f J h, norm_zero]; exact hC

lemma hasBoundedCoeffs_rename (he : Function.Injective e) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (rename e f) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun J => norm_coeff_rename_le he J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun d => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d)⟩

lemma supNorm_rename (he : Function.Injective e) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.supNorm (rename e f) = Desingularization.NonarchimedeanAnalysis.supNorm f :=
  le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun J => norm_coeff_rename_le he J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (fun d => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf d))
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun d => by rw [← coeff_rename_mapDomain he]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_rename he hf) _)

lemma evalTsum_rename (he : Function.Injective e) (x : τ → P) (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (rename e f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun s => x (e s)) f := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [← (Finsupp.mapDomain_injective he).tsum_eq]
  · congr 1; funext d
    rw [coeff_rename_mapDomain he, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  · intro J hJ
    by_contra h
    apply hJ
    simp only
    rw [coeff_rename_eq_zero_of_forall_ne f J (fun d hd => h ⟨d, hd⟩), zero_mul]

lemma map_rename {Q : Type u} [NormedField Q] (φ : P →+* Q) (f : MvPowerSeries σ P) :
    map φ (rename e f) = rename e (map φ f) := by
  unfold rename
  rw [map_subst (hasSubst_X_comp e)]
  simp [map_X]

end

section
variable {n : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma evalTsum_zero (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n F) : Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → F) f = constantCoeff f := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · simp
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (i := m) (Finsupp.mem_support_iff.2 hm)]
    · simp
    · simp [zero_pow hm]

theorem evalTsum_map_iterateFrobenius (p e : ℕ) [Fact p.Prime] [CharP F p] {x : Fin n → F} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n F}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => x m ^ p ^ e) (map (iterateFrobenius F p e) f) = Desingularization.NonarchimedeanAnalysis.evalTsum x f ^ p ^ e := by
  have hc : Continuous (iterateFrobenius F p e) := by
    have : (iterateFrobenius F p e : F → F) = fun y => y ^ p ^ e := funext fun y => iterateFrobenius_def p e y
    rw [this]; exact continuous_pow _
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  have hs : Summable (fun I : Fin n →₀ ℕ => coeff I f * I.prod fun m e => x m ^ e) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hx hf
  rw [← iterateFrobenius_def p e, hs.map_tsum _ hc]
  congr 1; funext I
  rw [coeff_map, map_mul, map_finsuppProd]
  congr 1
  unfold Finsupp.prod
  apply Finset.prod_congr rfl
  intro m _
  simp only [map_pow, iterateFrobenius_def]

end

end Desingularization.LogResolution.DeckTransformations.RenameVariables
