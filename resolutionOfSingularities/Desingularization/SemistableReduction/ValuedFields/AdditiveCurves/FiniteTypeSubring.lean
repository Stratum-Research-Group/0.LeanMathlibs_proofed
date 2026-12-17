import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.DistanceEstimate
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

lemma exists_common_denominator {ι : Type*} [Fintype ι] (σ : ι → M) (hσ : ∀ i, MemBaseField K' s (σ i)) :
    ∃ (a : ι → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
      ‖aeval s h‖ = 1 ∧ ∀ i, σ i = aeval s (a i) / aeval s h := by
  classical
  choose a h hh hσ using hσ
  have hP : ∀ T : Finset ι, ‖aeval s (∏ j ∈ T, h j)‖ = 1 := by
    intro T
    rw [map_prod, norm_prod]
    exact Finset.prod_eq_one (fun j _ => hh j)
  refine ⟨fun i => a i * ∏ j ∈ Finset.univ.erase i, h j, ∏ j, h j, hP _, fun i => ?_⟩
  rw [hσ i, ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i), map_mul, map_mul,
    mul_div_mul_right _ _ (eval_ne_zero (hP _))]

lemma exists_bound_of_finite {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ i, f i ≤ θ := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨max (Finset.univ.sup' hne f) 0, le_max_right _ _,
      max_lt ((Finset.sup'_lt_iff hne).2 (fun i _ => hf i)) one_pos,
      fun i => le_trans (Finset.le_sup' f (Finset.mem_univ i)) (le_max_left _ _)⟩
  · exact ⟨0, le_rfl, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ hne⟩

lemma exists_subring (D : ℕ) (hD : D ≠ 0) {θ : ℝ} (hθ : θ < 1) :
    ∃ R : ℝ, 1 < R ∧ R ^ D * θ < 1 ∧ R ^ D * (1 / 2) < 1 := by
  set θ' := max θ (1 / 2)
  have hθ'1 : θ' < 1 := max_lt hθ (by norm_num)
  have hθ'0 : 1 / 2 ≤ θ' := le_max_right _ _
  have hpos : 0 < θ' := lt_of_lt_of_le (by norm_num) hθ'0
  set L := (1 + 1 / θ') / 2
  have hL1 : 1 < L := by
    have : 1 < 1 / θ' := by rw [lt_div_iff₀ hpos]; linarith
    simp only [L]; linarith
  have hL0 : 0 ≤ L := by linarith
  refine ⟨L ^ (D⁻¹ : ℝ), Real.one_lt_rpow hL1 (by positivity), ?_, ?_⟩
  · rw [Real.rpow_inv_natCast_pow hL0 hD]
    calc L * θ ≤ L * θ' := mul_le_mul_of_nonneg_left (le_max_left _ _) hL0
      _ = (θ' + 1) / 2 := by simp only [L]; field_simp
      _ < 1 := by linarith
  · rw [Real.rpow_inv_natCast_pow hL0 hD]
    have : 1 / θ' ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
    simp only [L]; linarith

lemma exists_degree_bound {a : M} {E : Subfield M} {r : ℝ} (h : differential a E < r) : ∃ c ∈ E, ‖a - c‖ < r := by
  unfold differential at h
  obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt h
  exact ⟨c, c.2, hc⟩

lemma aeval_mem {K1 : Subfield M} (hK : K' ≤ K1) (hsK : ∀ i, s i ∈ K1)
    (g : MvPolynomial (Fin e) K') : aeval s g ∈ K1 := by
  rw [aeval_def, eval₂_eq]
  apply Subfield.sum_mem
  intro I _
  apply Subfield.mul_mem
  · exact hK (g.coeff I).2
  · apply Subfield.prod_mem
    intro i _
    exact Subfield.pow_mem _ (hsK i) _

variable (K') in
lemma charP_residueField (p : ℕ) [Fact p.Prime] [CharP M p] : CharP (localField K') p := by
  rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
  have h1 : ((p : valuationRing K') : K') = 0 := by
    have : ((p : K') : M) = 0 := by push_cast; exact CharP.cast_eq_zero M p
    push_cast; exact_mod_cast this
  have h2 : (p : valuationRing K') = 0 := Subtype.ext (by simpa using h1)
  rw [← map_natCast (IsLocalRing.residue (valuationRing K')) p, h2, map_zero]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers
