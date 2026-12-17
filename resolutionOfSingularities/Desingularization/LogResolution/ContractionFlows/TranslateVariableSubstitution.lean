import Desingularization.LogResolution.ContractionFlows.VariableSubstitution
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] {j : ℕ}

lemma coeff_C_add_X_pow (i : Fin j) (s : P) (n : ℕ) (J : Fin j →₀ ℕ) :
    coeff J ((C s + X i) ^ n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) =
      if J = Finsupp.single i (J i) then (n.choose (J i) : P) * s ^ (n - J i) else 0 := by
  classical
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      coeff J ((X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ k * C s ^ (n - k) * (n.choose k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
        = if k = J i ∧ J = Finsupp.single i (J i) then
            (n.choose (J i) : P) * s ^ (n - J i) else 0 := by
    intro k _
    rw [← map_natCast (C (σ := Fin j) (R := P)), ← map_pow, coeff_mul_C, coeff_mul_C,
      coeff_X_pow]
    by_cases hk : J = Finsupp.single i k
    · have hJi : J i = k := by rw [hk]; simp
      rw [if_pos hk, if_pos ⟨hJi.symm, hJi ▸ hk⟩, hJi]
      ring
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

lemma monomialSubst_single (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single i n) = τ i ^ n := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod_single_index]

theorem comp_translateSubst_substVar [IsUltrametricDist P] (x : Fin j → P) (i : Fin j) (g : PowerSeries P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) (substVar i g) = substVar i (taylorShift (x i) g) := by
  classical
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  set f : (Fin j →₀ ℕ) → P := fun I => coeff I (substVar i g) * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst x) I)
    with hf
  have hsupp : Function.support f ⊆ Set.range (Finsupp.single i) := by
    intro I hI
    have h1 : coeff I (substVar i g) ≠ 0 := fun h => hI (by simp [hf, h])
    rw [coeff_substVar] at h1
    split_ifs at h1 with h
    · exact ⟨I i, h.symm⟩
    · exact absurd rfl h1
  rw [← (Finsupp.single_injective i).tsum_eq hsupp]
  simp only [hf, coeff_single_substVar, monomialSubst_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst, coeff_C_add_X_pow]
  rw [coeff_substVar]
  split_ifs with hJ
  · set m := J i
    rw [taylorShift, PowerSeries.coeff_mk]
    set h : ℕ → P := fun n => PowerSeries.coeff n g * ((n.choose m : P) * x i ^ (n - m))
      with hh
    have hs2 : Function.support h ⊆ Set.range (fun l : ℕ => l + m) := by
      intro n hn
      by_cases hnm : n < m
      · exact absurd (by simp [hh, Nat.choose_eq_zero_of_lt hnm]) hn
      · exact ⟨n - m, by simp only; omega⟩
    rw [← (add_left_injective m).tsum_eq hs2]
    refine tsum_congr fun l => ?_
    simp only [hh, Nat.add_sub_cancel]
    ring
  · simp

end
end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierLevels
