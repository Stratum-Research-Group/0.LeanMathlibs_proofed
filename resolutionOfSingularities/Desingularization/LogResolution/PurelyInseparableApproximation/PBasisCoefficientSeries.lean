import Desingularization.LogResolution.PurelyInseparableApproximation.SeriesEvaluation
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {p : ℕ} [hp : Fact p.Prime]

noncomputable def digitAddPMul (J : σ → Fin p) (K : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun a => (J a : ℕ) + p * K a)

def modMultiIndex (K : σ →₀ ℕ) : σ → Fin p := fun a => ⟨K a % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def divMultiIndex (p : ℕ) (K : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun a => K a / p)

lemma digitAddPMul_apply (J : σ → Fin p) (K : σ →₀ ℕ) (a : σ) : digitAddPMul J K a = J a + p * K a := by
  simp [digitAddPMul]

lemma digitAddPMul_injective (J : σ → Fin p) : Function.Injective (digitAddPMul J) := by
  intro K K' h
  ext a
  have := congrArg (· a) h
  simp only [digitAddPMul_apply] at this
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by omega)

lemma modMultiIndex_digitAddPMul (J : σ → Fin p) (K : σ →₀ ℕ) : modMultiIndex (digitAddPMul J K) = J := by
  funext a
  apply Fin.ext
  simp only [modMultiIndex, digitAddPMul_apply]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J a).2]

lemma digitAddPMul_modMultiIndex_divMultiIndex (K : σ →₀ ℕ) : digitAddPMul (modMultiIndex (p := p) K) (divMultiIndex p K) = K := by
  ext a
  simp only [digitAddPMul_apply, modMultiIndex, divMultiIndex]
  simp [Nat.mod_add_div]

lemma monomialValue_digitAddPMul {R : Type u} [NormedCommRing R] (w : σ → R) (J : σ → Fin p) (K : σ →₀ ℕ) :
    monomialValue w (digitAddPMul J K) = (∏ x, w x ^ (J x : ℕ)) * monomialValue w K ^ p := by
  rw [monomialValue, monomialValue, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [digitAddPMul_apply, pow_add, pow_mul', Finset.prod_mul_distrib, Finset.prod_pow]

variable {F : Type u} [NormedField F] [IsUltrametricDist F] {j : ℕ} {u : Fin j → F}

noncomputable def pBasisCoords (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (c : F) : (Fin j → Fin p) → F := Classical.choose (hu.1 c)

lemma eq_sum_mul_pBasisCoords_pow (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (c : F) : c = ∑ I, evalMonomial u I * pBasisCoords hu c I ^ p :=
  Classical.choose_spec (hu.1 c)

lemma norm_pBasisCoords_pow_le (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (c : F) (I : Fin j → Fin p) : ‖pBasisCoords hu c I‖ ^ p ≤ ‖c‖ := by
  have h := (hu.2 (pBasisCoords hu c) I).1
  have e := eq_sum_mul_pBasisCoords_pow hu c
  calc ‖pBasisCoords hu c I‖ ^ p ≤ ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * pBasisCoords hu c I ^ p‖ := h
    _ = ‖c‖ := congrArg norm e.symm

noncomputable def pBasisCoeffSeries (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : MvPowerSeries σ F) (I : Fin j → Fin p) (J : σ → Fin p) :
    MvPowerSeries σ F := fun K => pBasisCoords hu (coeff (digitAddPMul J K) a) I

lemma coeff_pBasisCoeffSeries (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : MvPowerSeries σ F) (I : Fin j → Fin p) (J : σ → Fin p)
    (K : σ →₀ ℕ) : coeff K (pBasisCoeffSeries hu a I J) = pBasisCoords hu (coeff (digitAddPMul J K) a) I := rfl

lemma isRestricted_pBasisCoeffSeries (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a : MvPowerSeries σ F} (ha : Desingularization.NonarchimedeanAnalysis.IsRestricted a) (I : Fin j → Fin p)
    (J : σ → Fin p) : Desingularization.NonarchimedeanAnalysis.IsRestricted (pBasisCoeffSeries hu a I J) := by
  intro δ hδ
  apply ((ha (δ ^ p) (pow_pos hδ p)).preimage (digitAddPMul_injective J).injOn).subset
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

theorem evalSeriesVia_eq_sum_pBasisCoeffSeries_pow (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (h1 : ‖(1 : R)‖ ≤ 1) (hw : ∀ a, ‖w a‖ ≤ 1)
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) {a : MvPowerSeries σ F} (ha : Desingularization.NonarchimedeanAnalysis.IsRestricted a) :
    evalSeriesVia φ w a = ∑ I, ∑ J : σ → Fin p,
      φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeriesVia φ w (pBasisCoeffSeries hu a I J) ^ p := by
  classical
  set f : (σ →₀ ℕ) → R := fun K => φ (coeff K a) * monomialValue w K with hf
  have hJ : ∀ J : σ → Fin p, HasSum (fun K => f (digitAddPMul J K))
      (∑ I, φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeriesVia φ w (pBasisCoeffSeries hu a I J) ^ p) := by
    intro J
    have hI : ∀ I, HasSum (fun K => φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)) *
        (φ (coeff K (pBasisCoeffSeries hu a I J)) * monomialValue w K) ^ p)
        (φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeriesVia φ w (pBasisCoeffSeries hu a I J) ^ p) := by
      intro I
      have h0 := (hasSum_evalSeriesVia hφ h1 hw (isRestricted_pBasisCoeffSeries hu ha I J)).map (frobenius R p) continuous_frobenius
      have h2 := h0.mul_left (φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)))
      simpa only [Function.comp_def, frobenius_def] using h2
    have h3 := hasSum_sum (s := Finset.univ) fun I _ => hI I
    convert h3 using 1
    ext K
    have e := eq_sum_mul_pBasisCoords_pow hu (coeff (digitAddPMul J K) a)
    have e2 : φ (coeff (digitAddPMul J K) a) = ∑ I, φ (evalMonomial u I) * φ (pBasisCoords hu (coeff (digitAddPMul J K) a) I) ^ p := by
      conv_lhs => rw [e]
      simp only [map_sum, map_mul, map_pow]
    simp only [hf, e2, monomialValue_digitAddPMul, coeff_pBasisCoeffSeries, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hsum : HasSum f (∑ J : σ → Fin p,
      ∑ I, φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeriesVia φ w (pBasisCoeffSeries hu a I J) ^ p) := by
    have hg : ∀ J : σ → Fin p, HasSum (fun K => if modMultiIndex K = J then f K else 0)
        (∑ I, φ (evalMonomial u I) * (∏ x, w x ^ (J x : ℕ)) * evalSeriesVia φ w (pBasisCoeffSeries hu a I J) ^ p) := by
      intro J
      rw [← (digitAddPMul_injective J).hasSum_iff]
      · convert hJ J using 1
        ext K
        simp [modMultiIndex_digitAddPMul]
      · intro K hK
        rw [if_neg]
        rintro rfl
        exact hK ⟨divMultiIndex p K, digitAddPMul_modMultiIndex_divMultiIndex K⟩
    convert hasSum_sum (s := Finset.univ) fun J _ => hg J using 1
    ext K
    rw [Finset.sum_ite_eq]
    simp
  rw [(hasSum_evalSeriesVia hφ h1 hw ha).unique hsum, Finset.sum_comm]

end

end Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan
