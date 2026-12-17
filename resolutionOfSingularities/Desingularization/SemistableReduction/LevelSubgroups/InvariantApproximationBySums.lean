import Desingularization.SemistableReduction.LevelSubgroups.InvariantReductions
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, IsIsometry U δ)

include hiso in
lemma norm_sumOverAutomorphisms_le_one (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) : ‖(sumOverAutomorphisms U E hE y : P)‖ ≤ 1 := by
  simp only [sumOverAutomorphisms]
  push_cast
  exact norm_sum_le_of_forall_le_of_nonneg _ _ zero_le_one fun δ hδ => by rw [hiso δ ((mem_automorphismFinset U E hE).1 hδ)]; exact hy

include hiso in
theorem exists_norm_sub_sum_lt_one_of_invariant {χ : U.AA} (hχ1 : ‖(χ : P)‖ ≤ 1) (hχ : sumOverAutomorphisms U E hE χ = 1) (f : U.OO) (hf : ‖f‖ ≤ 1)
    (hfix : ∀ δ ∈ E, ∃ Δ, U.IsContractingExtension δ Δ ∧ Δ f = f) :
    ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ (m i : P) ∈ invariantSubring U E ∧ ‖(m i : P)‖ ≤ 1) ∧
      ‖f - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 := by
  classical
  obtain ⟨s, c, m, hc, hm, happ⟩ := exists_sum_isOrthonormal_norm_sub_lt_one U f hf
  choose! Δ hΔ hΔf using hfix
  refine ⟨s, c, fun i => sumOverAutomorphisms U E hE (χ * m i), fun i => ⟨hc i, (mem_invariantSubring_iff U E _).2 fun δ hδ =>
    map_sumOverAutomorphisms_of_mem U E hE hδ _, norm_sumOverAutomorphisms_le_one U E hE hiso _ (by
      push_cast; rw [norm_mul, hm.1 i, mul_one]; exact hχ1)⟩, ?_⟩
  set g := ∑ i, U.jO (c i) * U.jA (m i) with hg
  have hf_eq : f = ∑ δ ∈ automorphismFinset U E hE, Δ δ (U.jA χ * f) := by
    have : ∀ δ ∈ automorphismFinset U E hE, Δ δ (U.jA χ * f) = U.jA (δ χ) * f := by
      intro δ hδ
      have hδE := (mem_automorphismFinset U E hE).1 hδ
      rw [map_mul, (hΔ δ hδE).2.1, hΔf δ hδE]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← map_sum]
    change f = U.jA (sumOverAutomorphisms U E hE χ) * f
    rw [hχ, map_one, one_mul]
  have hsum2 : ∑ i, U.jO (c i) * U.jA (sumOverAutomorphisms U E hE (χ * m i)) =
      ∑ δ ∈ automorphismFinset U E hE, ∑ i, U.jO (c i) * U.jA (δ (χ * m i)) := by
    simp only [sumOverAutomorphisms, map_sum, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hsum2]
  conv_lhs => rw [hf_eq]
  rw [← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt_of_pos _ _ one_pos fun δ hδ => ?_
  have hδE := (mem_automorphismFinset U E hE).1 hδ
  obtain ⟨hΔn, hΔA, cΔ, hcΔ, hΔO⟩ := hΔ δ hδE
  choose c' hc'1 hc'2 using fun i => hΔO (c i)
  have e : Δ δ (U.jA χ * f) - ∑ i, U.jO (c i) * U.jA (δ (χ * m i)) =
      Δ δ (U.jA χ * (f - g)) + ∑ i, U.jO (c' i - c i) * U.jA (δ (χ * m i)) := by
    rw [mul_sub, map_sub, hg, Finset.mul_sum, map_sum]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    have : ∀ i, Δ δ (U.jA χ * (U.jO (c i) * U.jA (m i))) = U.jO (c' i) * U.jA (δ (χ * m i)) := by
      intro i
      rw [show U.jA χ * (U.jO (c i) * U.jA (m i)) = U.jO (c i) * U.jA (χ * m i) by rw [map_mul]; ring,
        map_mul, hc'1 i, hΔA]
    simp only [this]
    ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [hΔn]
    calc ‖U.jA χ * (f - g)‖ ≤ ‖U.jA χ‖ * ‖f - g‖ := norm_mul_le _ _
      _ ≤ 1 * ‖f - g‖ := mul_le_mul_of_nonneg_right ((norm_affinoidEmbedding_le U χ).trans hχ1) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact happ
  · refine norm_sum_lt_of_forall_lt_of_pos _ _ one_pos fun i _ => ?_
    calc ‖U.jO (c' i - c i) * U.jA (δ (χ * m i))‖ ≤ ‖U.jO (c' i - c i)‖ * ‖U.jA (δ (χ * m i))‖ :=
          norm_mul_le _ _
      _ ≤ max cΔ 0 * 1 := by
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (le_max_right _ _)
          · rw [norm_seriesEmbedding]
            refine (hc'2 i).trans ?_
            rcases le_or_gt cΔ 0 with h | h
            · exact (mul_nonpos_of_nonpos_of_nonneg h (supNorm_nonneg _)).trans (le_max_right _ _)
            · rw [max_eq_left h.le]
              exact mul_le_of_le_one_right h.le (supNorm_le (hc i))
          · refine (norm_affinoidEmbedding_le U _).trans ?_
            rw [hiso δ hδE]
            push_cast; rw [norm_mul, hm.1 i, mul_one]; exact hχ1
      _ < 1 := by rw [mul_one]; exact max_lt hcΔ one_pos

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
