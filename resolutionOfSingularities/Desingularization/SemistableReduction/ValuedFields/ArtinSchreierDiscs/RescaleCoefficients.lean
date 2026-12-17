import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.PowerSeriesEmbedding
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma rescale_coeff_pow (i : Fin j) (s : P) (n : ℕ) (J : Fin j →₀ ℕ) :
    coeff J ((C s + X i) ^ n : series j P) =
      if J = Finsupp.single i (J i) then (n.choose (J i) : P) * s ^ (n - J i) else 0 := by
  classical
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff J ((X i : series j P) ^ k * C s ^ (n - k) * (n.choose k : series j P))
      = if k = J i ∧ J = Finsupp.single i (J i) then
          (n.choose (J i) : P) * s ^ (n - J i) else 0 := by
    intro k _
    rw [← map_natCast (C (σ := Fin j) (R := P)), ← map_pow, coeff_mul_C, coeff_mul_C,
      coeff_X_pow]
    by_cases hk : J = Finsupp.single i k
    · have hJi : J i = k := by rw [hk]; simp
      rw [if_pos hk, if_pos ⟨hJi.symm, hJi ▸ hk⟩, hJi]; ring
    · rw [if_neg hk,
        if_neg (fun (h : k = J i ∧ J = Finsupp.single i (J i)) => hk (h.1 ▸ h.2))]
      ring
  rw [Finset.sum_congr rfl hterm]
  by_cases hJ : J = Finsupp.single i (J i)
  · simp only [hJ.symm, and_true]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) (J i)]
    split_ifs with h
    · rfl
    · rw [Finset.mem_range, not_lt] at h
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  · simp [hJ]

lemma rescale_monomial_single (τ : Fin j → series j P) (i : Fin j) (n : ℕ) :
    monomialSet τ (Finsupp.single i n) = τ i ^ n := by
  simp [monomialSet, Finsupp.prod_single_index]

theorem comp_recenter_embed [IsUltrametricDist P] (x : Fin j → P) (i : Fin j) (g : PowerSeries P) :
    comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) (embedding i g) = embedding i (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter (x i) g) := by
  classical
  ext J
  rw [coeff_comp]
  set f : (Fin j →₀ ℕ) → P := fun I => coeff I (embedding i g) * coeff J (monomialSet (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter x) I) with hf
  have hsupp : Function.support f ⊆ Set.range (Finsupp.single i) := by
    intro I hI
    have h1 : coeff I (embedding i g) ≠ 0 := fun h => hI (by simp [hf, h])
    rw [embed_coeff] at h1
    split_ifs at h1 with h
    · exact ⟨I i, h.symm⟩
    · exact absurd rfl h1
  rw [← (Finsupp.single_injective i).tsum_eq hsupp]
  simp only [hf, embed_coeff_single, rescale_monomial_single, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter, rescale_coeff_pow]
  rw [embed_coeff]
  split_ifs with hJ
  · set m := J i
    rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.recenter, PowerSeries.coeff_mk]
    set h : ℕ → P := fun n => PowerSeries.coeff n g * ((n.choose m : P) * x i ^ (n - m)) with hh
    have hs2 : Function.support h ⊆ Set.range (fun l : ℕ => l + m) := by
      intro n hn
      by_cases hnm : n < m
      · exact absurd (by simp [hh, Nat.choose_eq_zero_of_lt hnm]) hn
      · exact ⟨n - m, by simp only; omega⟩
    rw [← (add_left_injective m).tsum_eq hs2]
    refine tsum_congr fun l => ?_
    simp only [hh, Nat.add_sub_cancel]; ring
  · simp

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.WittSeriesCorrection
