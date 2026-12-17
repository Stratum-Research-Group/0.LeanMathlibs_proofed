import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.TransportAlongEmbedding
open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace SeriesTransport
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem hasSum_coeff_toPowerSeries_of_mem_axisRing [CompleteSpace Ω] (A : FormalFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1)
    {N : ℕ} {a : Fin N → Ω} {z' : L} {j : Fin N} {Φ : ParameterFamily L a} {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}
    {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω}
    (hΦ : IsFlowFamily A z' j Φ) (hSgS : (A.Sg : Set Ω) ⊆ S) (hz'S : (z' : Ω) ∈ S) (hz' : ‖(z' : Ω)‖ < 1)
    (haS : ∀ i, a i ∈ S)
    (htail : ∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S)
    (hπ1 : ∀ s : S, ‖π s‖ ≤ 1) (hπc : ∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1)
    (hπa : ∀ i (s : S), (s : Ω) = a i → π s = a i) (hπQ : ∀ (f : L) (s : S), (f : Ω) = s → π s = Q f)
    (f : L) (hf : (f : Ω) ∈ A.Sg) (sS : S) (hsS : (sS : Ω) = Φ.g f) :
    HasSum (fun e => Q (PowerSeries.coeff e (A.τ f)) * (Q z' * a j) ^ e) (π sS) := by
  set zS : S := ⟨z', hz'S⟩
  set aS : S := ⟨a j, haS j⟩
  have hπz : π zS = Q z' := hπQ z' zS rfl
  have hπaj : π aS = a j := hπa j aS rfl
  have hQz : ‖Q z'‖ < 1 := by rw [← hπz]; exact hπc zS hz'
  have haj : ‖a j‖ ≤ 1 := by rw [← hπaj]; exact hπ1 aS
  have hY : ‖Q z' * a j‖ ≤ ‖Q z'‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) haj
  have hY1 : ‖Q z' * a j‖ < 1 := hY.trans_lt hQz
  have hc : ∀ e, ‖Q (PowerSeries.coeff e (A.τ f))‖ ≤ 1 := fun e => hQ _ (A.Sg_co f e hf)
  have hsum := summable_norm_mul_pow_of_norm_le_one hY1 hc
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  let cS : ℕ → S := fun e => ⟨A.coeff e f, hSgS (A.Sg_co f e hf)⟩
  have hπc' : ∀ e, π (cS e) = Q (PowerSeries.coeff e (A.τ f)) := fun e => hπQ _ (cS e) rfl
  let P : ℕ → S := fun E => ∑ e ∈ Finset.range E, cS e * (zS * aS) ^ e
  have hPΩ : ∀ E, (P E : Ω) = ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e := by
    intro E; simp [P, cS, zS, aS]
  have hPπ : ∀ E, π (P E) = ∑ e ∈ Finset.range E, Q (PowerSeries.coeff e (A.τ f)) * (Q z' * a j) ^ e := by
    intro E; simp only [P, map_sum, map_mul, map_pow, hπc', hπz, hπaj]
  by_cases hz0 : (z' : Ω) = 0
  · have hz0' : z' = 0 := Subtype.val_injective hz0
    have hv : Φ.g f = f := by
      have h := hΦ.1 f hf
      rw [hz0, zero_mul] at h
      have h2 : HasSum (fun e : ℕ => A.coeff e f * (0 : Ω) ^ e) (f : Ω) := by
        convert hasSum_ite_zero_mul_pow (f : Ω) 0 using 1
        funext e; rcases e with _ | e
        · simp [FormalFlow.coeff, seriesCoeff_zero _ A.τ0]
        · simp
      exact h.unique h2
    have hs : π sS = Q f := hπQ f sS (by rw [hsS, hv])
    rw [hs]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun E hE => ?_
    rw [hz0', map_zero, zero_mul]
    obtain ⟨n, rfl⟩ : ∃ n, E = n + 1 := ⟨E - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun E => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hQz)
    set tS : S := ⟨_, htail f E hf⟩
    have hdec : sS - P E = zS ^ E * tS := by
      apply Subtype.val_injective
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, tS, hsS, hPΩ, zS]
      field_simp
    rw [norm_sub_rev, ← hPπ, ← map_sub, hdec, map_mul, map_pow, hπz, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hπ1 tS)

end SeriesTransport
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
