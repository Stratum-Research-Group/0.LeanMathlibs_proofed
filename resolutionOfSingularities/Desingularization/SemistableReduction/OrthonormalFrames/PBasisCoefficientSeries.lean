import Desingularization.SemistableReduction.OrthonormalFrames.RestrictedSeriesEvaluation
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]

noncomputable def addMulIndex (J : σ → Fin p) (K : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => (J a : ℕ) + p * K a)

def modIndex (K : σ →₀ ℕ) : σ → Fin p := fun a => ⟨K a % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def divIndex (p : ℕ) (K : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => K a / p)

lemma addMulIndex_apply (J : σ → Fin p) (K : σ →₀ ℕ) (a : σ) : addMulIndex J K a = J a + p * K a := by
  simp [addMulIndex]

lemma addMulIndex_injective (J : σ → Fin p) : Function.Injective (addMulIndex J) := by
  intro K K' h
  ext a
  have := congrArg (· a) h
  simp only [addMulIndex_apply] at this
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by omega)

lemma modIndex_addMulIndex (J : σ → Fin p) (K : σ →₀ ℕ) : modIndex (addMulIndex J K) = J := by
  funext a
  apply Fin.ext
  simp only [modIndex, addMulIndex_apply]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J a).2]

lemma addMulIndex_modIndex_divIndex (K : σ →₀ ℕ) : addMulIndex (modIndex (p := p) K) (divIndex p K) = K := by
  ext a
  simp only [addMulIndex_apply, modIndex, divIndex]
  simp [Nat.mod_add_div]

lemma monomialValue_addMulIndex {R : Type u} [NormedCommRing R] (w : σ → R) (J : σ → Fin p) (K : σ →₀ ℕ) :
    monomialValue w (addMulIndex J K) = (∏ x, w x ^ (J x : ℕ)) * monomialValue w K ^ p := by
  rw [monomialValue, monomialValue, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [addMulIndex_apply, pow_add, pow_mul', Finset.prod_mul_distrib, Finset.prod_pow]

variable {F : Type u} [NormedField F] [IsUltrametricDist F] {j : ℕ} {u : Fin j → F}

noncomputable def pBasisCoords (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (c : F) : (Fin j → Fin p) → F := Classical.choose (hu.1 c)

lemma eq_sum_basisMonomial_mul_pBasisCoords_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (c : F) : c = ∑ I, basisMonomial u I * pBasisCoords hu c I ^ p :=
  Classical.choose_spec (hu.1 c)

lemma norm_pBasisCoords_pow_le (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (c : F) (I : Fin j → Fin p) : ‖pBasisCoords hu c I‖ ^ p ≤ ‖c‖ := by
  have h := (hu.2 (pBasisCoords hu c) I).1
  have e := eq_sum_basisMonomial_mul_pBasisCoords_pow hu c
  calc ‖pBasisCoords hu c I‖ ^ p ≤ ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * pBasisCoords hu c I ^ p‖ := h
    _ = ‖c‖ := congrArg norm e.symm

noncomputable def pBasisCoeffSeries (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : MvPowerSeries σ F) (I : Fin j → Fin p) (J : σ → Fin p) :
    MvPowerSeries σ F := fun K => pBasisCoords hu (coeff (addMulIndex J K) a) I

lemma coeff_pBasisCoeffSeries (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : MvPowerSeries σ F) (I : Fin j → Fin p) (J : σ → Fin p)
    (K : σ →₀ ℕ) : coeff K (pBasisCoeffSeries hu a I J) = pBasisCoords hu (coeff (addMulIndex J K) a) I := rfl

lemma isRestricted_pBasisCoeffSeries (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a : MvPowerSeries σ F} (ha : Desingularization.NonarchimedeanAnalysis.IsRestricted a) (I : Fin j → Fin p)
    (J : σ → Fin p) : Desingularization.NonarchimedeanAnalysis.IsRestricted (pBasisCoeffSeries hu a I J) := by
  intro δ hδ
  apply ((ha (δ ^ p) (pow_pos hδ p)).preimage (addMulIndex_injective J).injOn).subset
  intro K hK
  simp only [Set.mem_ofPred_eq, coeff_pBasisCoeffSeries] at hK
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  exact (pow_le_pow_left₀ hδ.le hK p).trans (norm_pBasisCoords_pow_le hu _ I)

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]
  {F : Type u} [NormedField F] [IsUltrametricDist F] {j : ℕ} {u : Fin j → F}
  {R : Type u} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] [CharP R p]
  {φ : F →+* R} {w : σ → R}

lemma continuous_frobenius : Continuous (frobenius R p) := by
  convert continuous_pow (M := R) p using 1
  ext x; exact frobenius_def (R := R) (p := p) x

theorem evalSeries_eq_sum_pBasisCoeffSeries_pow (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (h1 : ‖(1 : R)‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a : MvPowerSeries σ F} (ha : Desingularization.NonarchimedeanAnalysis.IsRestricted a) :
    evalSeries φ w a = ∑ I, ∑ J : σ → Fin p,
      φ (basisMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeries φ w (pBasisCoeffSeries hu a I J) ^ p := by
  classical
  set f : (σ →₀ ℕ) → R := fun K => φ (coeff K a) * monomialValue w K with hf
  have hJ : ∀ J : σ → Fin p, HasSum (fun K => f (addMulIndex J K))
      (∑ I, φ (basisMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeries φ w (pBasisCoeffSeries hu a I J) ^ p) := by
    intro J
    have hI : ∀ I, HasSum (fun K => φ (basisMonomial u I) * (∏ x, w x ^ (J x : ℕ)) *
        (φ (coeff K (pBasisCoeffSeries hu a I J)) * monomialValue w K) ^ p)
        (φ (basisMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeries φ w (pBasisCoeffSeries hu a I J) ^ p) := by
      intro I
      have h0 := (hasSum_evalSeries hφ h1 hw (isRestricted_pBasisCoeffSeries hu ha I J)).map (frobenius R p) continuous_frobenius
      have h2 := h0.mul_left (φ (basisMonomial u I) * (∏ x, w x ^ (J x : ℕ)))
      simpa only [Function.comp_def, frobenius_def] using h2
    have h3 := hasSum_sum (s := Finset.univ) fun I _ => hI I
    convert h3 using 1
    ext K
    have e := eq_sum_basisMonomial_mul_pBasisCoords_pow hu (coeff (addMulIndex J K) a)
    have e2 : φ (coeff (addMulIndex J K) a) = ∑ I, φ (basisMonomial u I) * φ (pBasisCoords hu (coeff (addMulIndex J K) a) I) ^ p := by
      conv_lhs => rw [e]
      simp only [map_sum, map_mul, map_pow]
    simp only [hf, e2, monomialValue_addMulIndex, coeff_pBasisCoeffSeries, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hsum : HasSum f (∑ J : σ → Fin p,
      ∑ I, φ (basisMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeries φ w (pBasisCoeffSeries hu a I J) ^ p) := by
    have hg : ∀ J : σ → Fin p, HasSum (fun K => if modIndex K = J then f K else 0)
        (∑ I, φ (basisMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeries φ w (pBasisCoeffSeries hu a I J) ^ p) := by
      intro J
      rw [← (addMulIndex_injective J).hasSum_iff]
      · convert hJ J using 1
        ext K
        simp [modIndex_addMulIndex]
      · intro K hK
        rw [if_neg]
        rintro rfl
        exact hK ⟨divIndex p K, addMulIndex_modIndex_divIndex K⟩
    convert hasSum_sum (s := Finset.univ) fun J _ => hg J using 1
    ext K
    rw [Finset.sum_ite_eq]
    simp
  rw [(hasSum_evalSeries hφ h1 hw ha).unique hsum, Finset.sum_comm]

end

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSpan
