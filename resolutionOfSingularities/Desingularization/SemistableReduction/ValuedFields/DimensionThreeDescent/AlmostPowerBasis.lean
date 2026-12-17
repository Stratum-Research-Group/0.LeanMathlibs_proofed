import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.MonomialRepresentation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]
  {n : ℕ} {r : ℝ} {O : Subring (MvPowerSeries (Fin n) Ω)}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CharP H p] (ψ : O →+* H)

lemma degree_extension (K : Fin n → Fin p) : (exponent K).degree ≤ n * p := by
  rw [Finsupp.degree_eq_sum]
  simp only [extension_apply]
  exact degree_le K

theorem almostPowerBasis_generates (hr0 : 0 < r) (hr1 : r ≤ 1) (hO : ∀ f, f ∈ O ↔ IsBounded f)
    (hψ : ∀ f : O, ‖ψ f‖ = WeightSpace r (f : MvPowerSeries (Fin n) Ω))
    (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d) (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c)
    (a : Fin n → Ω) (z : Fin n → O) (ha : ∀ s, ‖a s‖ ≤ 1)
    (hz : ∀ s, (z s : MvPowerSeries (Fin n) Ω) = C (a s) + X s) :
    AlmostPullback p (fun s => ψ (z s)) (r⁻¹ ^ (n * p)) := by
  have hCmem : ∀ c : Ω, (C c : MvPowerSeries (Fin n) Ω) ∈ O := fun c => (hO _).2 (hasBoundedCoeffs_C c)
  set u : Fin n → H := fun s => ψ ⟨X s, X_mem hO s⟩ with hu_def
  set β : Fin n → H := fun s => ψ ⟨C (rt (a s)), hCmem _⟩ with hβ_def
  have hzs : ∀ s, ψ (z s) = u s + β s ^ p := by
    intro s
    rw [hu_def, hβ_def]
    dsimp only
    rw [← map_pow, ← map_add]
    congr 1
    apply Subtype.ext
    push_cast
    rw [hz, ← map_pow, hrt, add_comm]
  have hβ : ∀ s, ‖β s‖ ≤ 1 := by
    intro s
    rw [hβ_def]; dsimp only
    rw [hψ]
    show WeightSpace r (C (rt (a s))) ≤ 1
    rw [weight_C hr0 hr1]
    have h1 : ‖rt (a s)‖ ^ p ≤ 1 := by rw [← norm_pow, hrt]; exact ha s
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h1
  have hnegβ : ∀ s, (-β s) ^ p = -(β s ^ p) := by
    intro s
    have : ExpChar H p := ExpChar.prime hp.out
    simpa [frobenius_def] using map_neg (frobenius H p) (β s)
  refine ⟨?_, ?_, ?_⟩
  · intro s
    dsimp only
    rw [hψ, hz]
    exact weight_C_mul_X_le hr0.le hr1 (ha s) s
  · intro x
    obtain ⟨c, hc⟩ := exists_representation ψ hO rt hrt hfrac x
    refine ⟨fun I => ∑ K, valueGroup (fun s => -β s) K I * c K, ?_⟩
    rw [hc]
    have hu : ∀ s, ψ ⟨X s, X_mem hO s⟩ = ψ (z s) + (-β s) ^ p := by
      intro s; rw [hnegβ, hzs]; ring
    simp_rw [hu]
    exact expand_sum (fun s => ψ (z s)) (fun s => -β s) c
  · intro a' J
    dsimp only
    set b : (Fin n → Fin p) → H := fun K => ∑ I, valueGroup β I K * a' I with hb_def
    have hy : ∑ I, (∏ s, ψ (z s) ^ (I s : ℕ)) * a' I ^ p =
        ∑ K, (∏ s, u s ^ (K s : ℕ)) * b K ^ p := by
      simp only [hzs]; exact expand_sum u β a'
    obtain ⟨K0, -, hK0⟩ := Finset.univ.exists_max_image (fun K => ‖b K‖) Finset.univ_nonempty
    have ht := norm_add_le_max hβ a' (B := ‖b K0‖) (fun K => hK0 K (Finset.mem_univ K)) J
    have hN := le_norm_decomposition ψ hr0 hr1 hO hψ hfrac b K0
    have hrr : r ^ (n * p) ≤ r ^ (exponent K0).degree := pow_le_pow_of_le_one hr0.le hr1 (degree_extension K0)
    have hrp : 0 < r ^ (n * p) := pow_pos hr0 _
    rw [hy, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hrp]
    calc ‖a' J‖ ^ p * r ^ (n * p) ≤ ‖b K0‖ ^ p * r ^ (exponent K0).degree :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht p) hrr hrp.le (pow_nonneg (norm_nonneg _) _)
      _ = r ^ (exponent K0).degree * ‖b K0‖ ^ p := mul_comm _ _
      _ ≤ _ := hN

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm
