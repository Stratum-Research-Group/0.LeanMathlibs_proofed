import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RestrictedSeriesEvaluation
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]

noncomputable def combination (J : σ → Fin p) (K : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => (J a : ℕ) + p * K a)

def remainder (K : σ →₀ ℕ) : σ → Fin p := fun a => ⟨K a % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def quotient (p : ℕ) (K : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => K a / p)

lemma combineIndex_apply (J : σ → Fin p) (K : σ →₀ ℕ) (a : σ) : combination J K a = J a + p * K a := by
  simp [combination]

lemma combineIndex_injective (J : σ → Fin p) : Function.Injective (combination J) := by
  intro K K' h
  ext a
  have := congrArg (· a) h
  simp only [combineIndex_apply] at this
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by omega)

lemma mod_combineIndex (J : σ → Fin p) (K : σ →₀ ℕ) : remainder (combination J K) = J := by
  funext a
  apply Fin.ext
  simp only [remainder, combineIndex_apply]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J a).2]

lemma combineIndex_mod_div (K : σ →₀ ℕ) : combination (remainder (p := p) K) (quotient p K) = K := by
  ext a
  simp only [combineIndex_apply, remainder, quotient]
  simp [Nat.mod_add_div]

lemma restrictedMonomial_combineIndex {R : Type u} [NormedCommRing R] (w : σ → R) (J : σ → Fin p) (K : σ →₀ ℕ) :
    monomialRing w (combination J K) = (∏ x, w x ^ (J x : ℕ)) * monomialRing w K ^ p := by
  rw [monomialRing, monomialRing, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [combineIndex_apply, pow_add, pow_mul', Finset.prod_mul_distrib, Finset.prod_pow]

variable {F : Type u} [NormedField F] [IsUltrametricDist F] {j : ℕ} {u : Fin j → F}

noncomputable def alpha (hu : IsOrthogonalBasis p u) (c : F) : (Fin j → Fin p) → F := Classical.choose (hu.1 c)

lemma exponentBound_spec (hu : IsOrthogonalBasis p u) (c : F) : c = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I * alpha hu c I ^ p :=
  Classical.choose_spec (hu.1 c)

lemma exponentBound_le (hu : IsOrthogonalBasis p u) (c : F) (I : Fin j → Fin p) : ‖alpha hu c I‖ ^ p ≤ ‖c‖ := by
  have h := (hu.2 (alpha hu c) I).1
  have e := exponentBound_spec hu c
  calc ‖alpha hu c I‖ ^ p ≤ ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * alpha hu c I ^ p‖ := h
    _ = ‖c‖ := congrArg norm e.symm

noncomputable def beta (hu : IsOrthogonalBasis p u) (a : MvPowerSeries σ F) (I : Fin j → Fin p) (J : σ → Fin p) :
    MvPowerSeries σ F := fun K => alpha hu (coeff (combination J K) a) I

lemma coeff_residualSeries (hu : IsOrthogonalBasis p u) (a : MvPowerSeries σ F) (I : Fin j → Fin p) (J : σ → Fin p)
    (K : σ →₀ ℕ) : coeff K (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J) = alpha hu (coeff (combination J K) a) I := rfl

lemma isRestricted_residualSeries (hu : IsOrthogonalBasis p u) {a : MvPowerSeries σ F} (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted a) (I : Fin j → Fin p)
    (J : σ → Fin p) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J) := by
  intro δ hδ
  apply ((ha (δ ^ p) (pow_pos hδ p)).preimage (combineIndex_injective J).injOn).subset
  intro K hK
  simp only [Set.mem_ofPred_eq, coeff_residualSeries] at hK
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact (pow_le_pow_left₀ hδ.le hK p).trans (exponentBound_le hu _ I)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]
  {F : Type u} [NormedField F] [IsUltrametricDist F] {j : ℕ} {u : Fin j → F}
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [CharP R p]
  {φ : F →+* R} {w : σ → R}

lemma continuous_frobenius : Continuous (frobenius R p) := by
  convert continuous_pow (M := R) p using 1
  ext x; exact frobenius_def (R := R) (p := p) x

theorem evalRestricted_decompose (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (h1 : ‖(1 : R)‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1)
    (hu : IsOrthogonalBasis p u) {a : MvPowerSeries σ F} (ha : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted a) :
    evalRing φ w a = ∑ I, ∑ J : σ → Fin p,
      φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalRing φ w (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J) ^ p := by
  classical
  set f : (σ →₀ ℕ) → R := fun K => φ (coeff K a) * monomialRing w K with hf
  have hJ : ∀ J : σ → Fin p, HasSum (fun K => f (combination J K))
      (∑ I, φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalRing φ w (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J) ^ p) := by
    intro J
    have hI : ∀ I, HasSum (fun K => φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)) *
        (φ (coeff K (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J)) * monomialRing w K) ^ p)
        (φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalRing φ w (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J) ^ p) := by
      intro I
      have h0 := (hasSum_evalRestricted hφ h1 hw (isRestricted_residualSeries hu ha I J)).map (frobenius R p) continuous_frobenius
      have h2 := h0.mul_left (φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)))
      simpa only [Function.comp_def, frobenius_def] using h2
    have h3 := hasSum_sum (s := Finset.univ) fun I _ => hI I
    convert h3 using 1
    ext K
    have e := exponentBound_spec hu (coeff (combination J K) a)
    have e2 : φ (coeff (combination J K) a) = ∑ I, φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * φ (alpha hu (coeff (combination J K) a) I) ^ p := by
      conv_lhs => rw [e]
      simp only [_root_.map_sum, _root_.map_mul, map_pow]
    simp only [hf, e2, restrictedMonomial_combineIndex, coeff_residualSeries, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hsum : HasSum f (∑ J : σ → Fin p,
      ∑ I, φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalRing φ w (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J) ^ p) := by
    have hg : ∀ J : σ → Fin p, HasSum (fun K => if remainder K = J then f K else 0)
        (∑ I, φ (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalRing φ w (_root_.Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation.beta hu a I J) ^ p) := by
      intro J
      rw [← (combineIndex_injective J).hasSum_iff]
      · convert hJ J using 1
        ext K
        simp [mod_combineIndex]
      · intro K hK
        rw [if_neg]
        rintro rfl
        exact hK ⟨quotient p K, combineIndex_mod_div K⟩
    convert hasSum_sum (s := Finset.univ) fun J _ => hg J using 1
    ext K
    rw [Finset.sum_ite_eq]
    simp
  rw [(hasSum_evalRestricted hφ h1 hw ha).unique hsum, Finset.sum_comm]

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RestrictedEvaluation
