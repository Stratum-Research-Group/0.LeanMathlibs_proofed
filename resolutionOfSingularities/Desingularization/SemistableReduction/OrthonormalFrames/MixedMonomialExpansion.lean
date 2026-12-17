import Desingularization.SemistableReduction.OrthonormalFrames.MixedMonomials
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.SemistableReduction.AffinoidFrames

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] {p : ℕ} [hp : Fact p.Prime]
  [CharP E p] {K' : Subfield E} {j m : ℕ} {u : Fin j → K'} {w : Fin m → E}

lemma exists_memTateAlgebra_eq_sum_mixedMonomial_mul_pow (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hw : ∀ k, ‖w k‖ ≤ 1) {t : E} (ht : MemTateAlgebra K' w t) :
    ∃ c : (Fin j → Fin p) × (Fin m → Fin p) → E, (∀ α, MemTateAlgebra K' w (c α)) ∧
      t = ∑ α, mixedMonomial u w α * c α ^ p := by
  classical
  obtain ⟨ρ, s, hsr, hsc, rfl⟩ := ht
  choose a haK hab hae using fun N0 => exists_eq_sum_subfieldMonomial_mul_pow u hO (coeff N0 s) (hsc N0).1
  let d : (Fin j → Fin p) × (Fin m → Fin p) → MvPowerSeries (Fin m) E :=
    fun α N => a (modAddMulEquiv (α.2, N)) α.1
  have hdc : ∀ α N, coeff N (d α) = a (modAddMulEquiv (α.2, N)) α.1 := fun α N => rfl
  have hdr : ∀ α, Desingularization.NonarchimedeanAnalysis.IsRestricted (d α) := by
    intro α δ hδ
    set δ' := min δ 1
    have hδ' : 0 < δ' := lt_min hδ one_pos
    have hfin := hsr (δ' ^ p) (pow_pos hδ' p)
    apply (hfin.preimage (f := fun N => (modAddMulEquiv (m := m) (p := p)) (α.2, N))
      (fun N _ N' _ h => (Prod.ext_iff.1 ((modAddMulEquiv (m := m) (p := p)).injective h)).2)).subset
    intro N hN
    simp only [Set.mem_ofPred_eq, hdc] at hN ⊢
    calc δ' ^ p ≤ ‖a (modAddMulEquiv (α.2, N)) α.1‖ ^ p :=
          pow_le_pow_left₀ hδ'.le ((min_le_left _ _).trans hN) p
      _ ≤ _ := hab _ _
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hsc 0).2
  have hdb : ∀ α N, ‖coeff N (d α)‖ ≤ max 1 ρ := by
    intro α N
    rw [hdc]
    by_cases h1 : ‖a (modAddMulEquiv (α.2, N)) α.1‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      calc ‖a (modAddMulEquiv (α.2, N)) α.1‖ ≤ ‖a (modAddMulEquiv (α.2, N)) α.1‖ ^ p :=
            le_self_pow₀ h1.le hp.out.ne_zero
        _ ≤ _ := hab _ _
        _ ≤ ρ := (hsc _).2
        _ ≤ _ := le_max_right _ _
  have hsig : pBasisFrobeniusSum (subfieldMonomial u) d = s := by
    ext N0
    obtain ⟨⟨J, N⟩, rfl⟩ := (modAddMulEquiv (m := m) (p := p)).surjective N0
    rw [coeff_modAddMulEquiv_pBasisFrobeniusSum, hae]
    exact Finset.sum_congr rfl fun I _ => rfl
  refine ⟨fun α => Desingularization.NonarchimedeanAnalysis.evalTsum w (d α), fun α => ⟨max 1 ρ, d α, hdr α, fun N => ⟨by rw [hdc]; exact haK _ _,
    hdb α N⟩, rfl⟩, ?_⟩
  rw [← hsig, evalAt_pBasisFrobeniusSum hw (subfieldMonomial u) (norm_subfieldMonomial_le_one u hO) d hdr]
  rfl

lemma norm_le_of_sum_mixedMonomial_le_of_memTateAlgebra (hO : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (hG : IsGaussVariables K' w) {κ : (Fin j → Fin p) × (Fin m → Fin p) → E}
    (hκ : ∀ α, MemTateAlgebra K' w (κ α)) {B : ℝ} (hB : 0 ≤ B) (hS : ‖∑ α, mixedMonomial u w α * κ α ^ p‖ ≤ B ^ p)
    (α : (Fin j → Fin p) × (Fin m → Fin p)) : ‖κ α‖ ≤ B := by
  classical
  have hw : ∀ k, ‖w k‖ ≤ 1 := hG.1
  choose ρ d hdr hdc hde using hκ
  have hsig : Desingularization.NonarchimedeanAnalysis.evalTsum w (pBasisFrobeniusSum (subfieldMonomial u) d) = ∑ α, mixedMonomial u w α * κ α ^ p := by
    rw [evalAt_pBasisFrobeniusSum hw (subfieldMonomial u) (norm_subfieldMonomial_le_one u hO) d hdr]
    exact Finset.sum_congr rfl fun α _ => by rw [hde]; rfl
  have hsK : ∀ N0, coeff N0 (pBasisFrobeniusSum (subfieldMonomial u) d) ∈ K' := by
    intro N0
    obtain ⟨⟨J, N⟩, rfl⟩ := (modAddMulEquiv (m := m) (p := p)).surjective N0
    rw [coeff_modAddMulEquiv_pBasisFrobeniusSum]
    refine K'.sum_mem fun I _ => K'.mul_mem ?_ (K'.pow_mem (hdc _ N).1 _)
    unfold subfieldMonomial
    exact K'.prod_mem fun i _ => K'.pow_mem (u i).2 _
  have hcoef : ∀ N, ‖coeff N (d α)‖ ≤ B := by
    intro N
    have h1 := norm_coeff_le_norm_evalAt_of_isGaussVariables hG (isRestricted_pBasisFrobeniusSum (subfieldMonomial u) (norm_subfieldMonomial_le_one u hO) d hdr) hsK (modAddMulEquiv (α.2, N))
    rw [coeff_modAddMulEquiv_pBasisFrobeniusSum, hsig] at h1
    have h2 := norm_pow_le_norm_sum_subfieldMonomial_mul_pow u hO (fun I => coeff N (d (I, α.2))) (fun I => (hdc _ N).1) α.1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB hp.out.ne_zero).1 (h2.trans (h1.trans hS))
  rw [← hde]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm hw _ (isBdd_of_isRestr (hdr α))).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hB hcoef)

end

end Desingularization.SemistableReduction.AffinoidFrames.TateDecomposition
