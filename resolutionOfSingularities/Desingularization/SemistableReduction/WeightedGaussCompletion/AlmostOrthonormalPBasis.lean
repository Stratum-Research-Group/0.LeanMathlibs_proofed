import Desingularization.SemistableReduction.WeightedGaussCompletion.WeightedNorm

open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.WeightedNormMonomials

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]
  {n : ℕ} {r : ℝ} {O : Subring (MvPowerSeries (Fin n) Ω)}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CharP H p] (ψ : O →+* H)

lemma degree_exponent_le_mul (K : Fin n → Fin p) : (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree ≤ n * p := by
  rw [Finsupp.degree_eq_sum]
  simp only [Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent_apply]
  exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedDegree_le K

theorem isAlmostOrthonormalPBasis_of_eq_C_add_X (hr0 : 0 < r) (hr1 : r ≤ 1) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hψ : ∀ f : O, ‖ψ f‖ = Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω))
    (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d) (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c)
    (a : Fin n → Ω) (z : Fin n → O) (ha : ∀ s, ‖a s‖ ≤ 1)
    (hz : ∀ s, (z s : MvPowerSeries (Fin n) Ω) = C (a s) + X s) :
    IsAlmostOrthonormalPBasis p (fun s => ψ (z s)) (r⁻¹ ^ (n * p)) := by
  have hCmem : ∀ c : Ω, (C c : MvPowerSeries (Fin n) Ω) ∈ O := fun c => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)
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
    show Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (C (rt (a s))) ≤ 1
    rw [weightedNorm_C hr0 hr1]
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
    exact weightedNorm_C_add_X_le_one hr0.le hr1 (ha s) s
  · intro x
    obtain ⟨c, hc⟩ := exists_eq_sum_monomial_mul_pow ψ hO rt hrt hfrac x
    refine ⟨fun I => ∑ K, Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.binomialMatrix (fun s => -β s) K I * c K, ?_⟩
    rw [hc]
    have hu : ∀ s, ψ ⟨X s, X_mem hO s⟩ = ψ (z s) + (-β s) ^ p := by
      intro s; rw [hnegβ, hzs]; ring
    simp_rw [hu]
    exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.sum_prod_add_pow_mul_pow_eq (fun s => ψ (z s)) (fun s => -β s) c
  · intro a' J
    dsimp only
    set b : (Fin n → Fin p) → H := fun K => ∑ I, Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.binomialMatrix β I K * a' I with hb_def
    have hy : ∑ I, (∏ s, ψ (z s) ^ (I s : ℕ)) * a' I ^ p =
        ∑ K, (∏ s, u s ^ (K s : ℕ)) * b K ^ p := by
      simp only [hzs]; exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.sum_prod_add_pow_mul_pow_eq u β a'
    obtain ⟨K0, -, hK0⟩ := Finset.univ.exists_max_image (fun K => ‖b K‖) Finset.univ_nonempty
    have ht := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.norm_le_of_norm_sum_binomialMatrix_mul_le hβ a' (B := ‖b K0‖) (fun K => hK0 K (Finset.mem_univ K)) J
    have hN := pow_degree_mul_norm_pow_le_norm_sum ψ hr0 hr1 hO hψ hfrac b K0
    have hrr : r ^ (n * p) ≤ r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K0).degree := pow_le_pow_of_le_one hr0.le hr1 (degree_exponent_le_mul K0)
    have hrp : 0 < r ^ (n * p) := pow_pos hr0 _
    rw [hy, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hrp]
    calc ‖a' J‖ ^ p * r ^ (n * p) ≤ ‖b K0‖ ^ p * r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K0).degree :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ht p) hrr hrp.le (pow_nonneg (norm_nonneg _) _)
      _ = r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K0).degree * ‖b K0‖ ^ p := mul_comm _ _
      _ ≤ _ := hN

end
end Desingularization.SemistableReduction.AdditivePolynomials.WeightedNormMonomials
