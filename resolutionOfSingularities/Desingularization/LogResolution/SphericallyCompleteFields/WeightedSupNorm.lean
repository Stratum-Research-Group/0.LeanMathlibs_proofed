import Desingularization.WeightedSupNorm.UltrametricNormFractionField
import Desingularization.WeightedSupNorm.PthRootDecomposition
import Desingularization.WeightedSupNorm.BinomialMatrix
import Desingularization.LogResolution.UniformizationStates.TriangularFrames
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.ReducedExponent

section
variable {n : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {r : ℝ}

lemma weightedSupNorm_C (hr0 : 0 < r) (hr1 : r ≤ 1) (c : E) : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (C c : MvPowerSeries (Fin n) E) = ‖c‖ := by
  refine le_antisymm (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_le fun I => ?_) ?_
  · rw [coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  · simpa using Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.le_weightedSupNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (σ := Fin n) c) hr0.le hr1 0

lemma weightedSupNorm_le_one {f : MvPowerSeries (Fin n) E} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : ∀ I, ‖coeff I f‖ ≤ 1) : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r f ≤ 1 :=
  Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm_le fun I => mul_le_one₀ (h I) (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)

lemma weightedSupNorm_C_add_X_le_one (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {c : E} (hc : ‖c‖ ≤ 1) (s : Fin n) :
    Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (C c + X s : MvPowerSeries (Fin n) E) ≤ 1 := by
  refine weightedSupNorm_le_one hr0 hr1 fun I => ?_
  rw [map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [coeff_C]; split_ifs <;> simp [hc]
  · rw [coeff_X]; split_ifs <;> simp

end

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]
  {n : ℕ} {r : ℝ} {O : Subring (MvPowerSeries (Fin n) Ω)}
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CharP H p] (ψ : O →+* H)

lemma X_mem (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (s : Fin n) : (X s : MvPowerSeries (Fin n) Ω) ∈ O :=
  (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X s)

lemma monomial_reducedExponent_mem (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin n → Fin p) :
    monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω) ∈ O := (hO _).2 (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.hasBoundedCoeffs_monomial _)

lemma monomial_reducedExponent_eq_prod (J : Fin n → Fin p) :
    monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω) = ∏ s, (X s : MvPowerSeries (Fin n) Ω) ^ (J s : ℕ) := by
  rw [monomial_one_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent_apply]

lemma apply_monomial_reducedExponent_eq_prod (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (J : Fin n → Fin p) :
    ψ ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ = ∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ) := by
  have : (⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ : O) = ∏ s, (⟨X s, X_mem hO s⟩ : O) ^ (J s : ℕ) := by
    apply Subtype.ext; push_cast; exact monomial_reducedExponent_eq_prod J
  rw [this, map_prod]; simp only [map_pow]

include hp in
lemma exists_common_denominator (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d) {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : ι → H) : ∃ D : O, ψ D ≠ 0 ∧ ∀ i, ∃ g : O, ψ g = ψ D * b i := by
  choose f d hd hb using fun i => hfrac (b i)
  refine ⟨∏ i, d i, by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hd i,
    fun i => ⟨f i * ∏ j ∈ Finset.univ.erase i, d j, ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hb i]
  field_simp
  exact (mul_div_cancel_right₀ _ (hd i)).symm

theorem pow_degree_mul_norm_pow_le_norm_sum (hr0 : 0 < r) (hr1 : r ≤ 1) (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    (hψ : ∀ f : O, ‖ψ f‖ = Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (f : MvPowerSeries (Fin n) Ω))
    (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d)
    (b : (Fin n → Fin p) → H) (K : Fin n → Fin p) :
    r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree * ‖b K‖ ^ p ≤ ‖∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * b J ^ p‖ := by
  obtain ⟨D, hD, hg⟩ := exists_common_denominator ψ hfrac b
  choose g hg using hg
  set G : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω := fun J => (g J : MvPowerSeries (Fin n) Ω)
  have hGb : ∀ J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G J) := fun J => (hO _).1 (g J).2
  have hsum : (ψ D) ^ p * ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * b J ^ p =
      ψ (∑ J, ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ * g J ^ p) := by
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, hg J, apply_monomial_reducedExponent_eq_prod ψ hO J, mul_pow]; ring
  have hcoe : ((∑ J, ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ * g J ^ p : O) :
      MvPowerSeries (Fin n) Ω) = ∑ J, monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω) * G J ^ p := by
    push_cast; rfl
  have h1 := Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.pow_mul_weightedSupNorm_pow_le hr0 hr1 G hGb K
  have h2 : Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.weightedSupNorm r (G K) = ‖ψ D‖ * ‖b K‖ := by rw [← hψ, hg K, norm_mul]
  rw [h2, mul_pow, ← hcoe, ← hψ, ← hsum, norm_mul, norm_pow] at h1
  have hDp : 0 < ‖ψ D‖ ^ p := pow_pos (norm_pos_iff.2 hD) _
  refine le_of_mul_le_mul_left ?_ hDp
  calc ‖ψ D‖ ^ p * (r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree * ‖b K‖ ^ p)
      = r ^ (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent K).degree * (‖ψ D‖ ^ p * ‖b K‖ ^ p) := by ring
    _ ≤ _ := h1

theorem exists_eq_sum_prod_X_pow_mul_pow (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c)
    (hfrac : ∀ x : H, ∃ f d : O, ψ d ≠ 0 ∧ x = ψ f / ψ d) (x : H) :
    ∃ c : (Fin n → Fin p) → H, x = ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * c J ^ p := by
  obtain ⟨f, d, hd, rfl⟩ := hfrac x
  set F : O := f * d ^ (p - 1) with hFdef
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F : MvPowerSeries (Fin n) Ω) := (hO _).1 F.2
  let g : (Fin n → Fin p) → O := fun J => ⟨Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.pthRootPart rt (F : MvPowerSeries (Fin n) Ω) J,
    (hO _).2 (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.hasBoundedCoeffs_pthRootPart rt hrt hFb J)⟩
  have hF : F = ∑ J, ⟨monomial (Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.reducedExponent J) (1 : Ω), monomial_reducedExponent_mem hO J⟩ * g J ^ p := by
    apply Subtype.ext; push_cast; exact Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm.eq_sum_monomial_mul_pthRootPart_pow rt hrt _
  refine ⟨fun J => ψ (g J) / ψ d, ?_⟩
  have hdp : ψ d ^ p ≠ 0 := pow_ne_zero _ hd
  have hψF : ψ F = ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * ψ (g J) ^ p := by
    rw [hF, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, map_pow, apply_monomial_reducedExponent_eq_prod ψ hO J]
  have hS : ∑ J, (∏ s, ψ ⟨X s, X_mem hO s⟩ ^ (J s : ℕ)) * (ψ (g J) / ψ d) ^ p = ψ F / ψ d ^ p := by
    rw [hψF, Finset.sum_div]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [div_pow, mul_div_assoc]
  rw [hS, hFdef, map_mul, map_pow, div_eq_div_iff hd hdp, mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hp.out.one_le]

end
end Desingularization.LogResolution.AdditivePolynomials.ReducedExponent
