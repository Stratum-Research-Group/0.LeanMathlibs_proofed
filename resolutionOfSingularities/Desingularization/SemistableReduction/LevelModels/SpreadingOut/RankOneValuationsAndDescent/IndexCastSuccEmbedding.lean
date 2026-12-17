import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormallyUnramifiedOrderIdeal
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def indexCastSuccEmbedding (r c d : ℕ) : (Fin r ⊕ Fin c ⊕ Fin d) ↪ (Fin (r + 1) ⊕ Fin c ⊕ Fin d) :=
  Function.Embedding.sumMap Fin.castSuccEmb (Function.Embedding.refl _)

theorem indexCastSuccEmbedding_inl (r c d : ℕ) (i : Fin r) : indexCastSuccEmbedding r c d (Sum.inl i) = Sum.inl (Fin.castSucc i) := rfl

theorem indexCastSuccEmbedding_inr (r c d : ℕ) (i : Fin c ⊕ Fin d) : indexCastSuccEmbedding r c d (Sum.inr i) = Sum.inr i := rfl

theorem inl_last_notMem_range_indexCastSuccEmbedding (r c d : ℕ) : (Sum.inl (Fin.last r) : Fin (r + 1) ⊕ Fin c ⊕ Fin d) ∉ Set.range (indexCastSuccEmbedding r c d) := by
  rintro ⟨i | i, hi⟩
  · rw [indexCastSuccEmbedding_inl] at hi
    exact (Fin.castSucc_lt_last i).ne (Sum.inl_injective hi)
  · rw [indexCastSuccEmbedding_inr] at hi
    exact Sum.inr_ne_inl hi

theorem mem_range_indexCastSuccEmbedding (r c d : ℕ) (i : Fin (r + 1) ⊕ Fin c ⊕ Fin d) (hi : i ≠ Sum.inl (Fin.last r)) :
    i ∈ Set.range (indexCastSuccEmbedding r c d) := by
  rcases i with i | i
  · induction i using Fin.lastCases with
    | last => exact absurd rfl hi
    | cast i => exact ⟨Sum.inl i, rfl⟩
  · exact ⟨Sum.inr i, rfl⟩

theorem embedding_coeff_embDomain_indexCastSuccEmbedding {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {r c d : ℕ}
    (e : Fin r → K) (es : Fin (r + 1) → L.formField) (hes : ∀ i, L.incl (es (Fin.castSucc i)) = e i)
    (ϖ' : g.Eb) (hlast : L.incl (es (Fin.last r)) = algebraMap g.Eb K ϖ')
    (y : Fin c → K) (ys : Fin c → L.formField) (hys : ∀ i, L.incl (ys i) = y i)
    (W : Fin d → K) (Ws : Fin d → L.formField) (hWs : ∀ i, L.incl (Ws i) = W i)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin kk (Set.range (Sum.elim es (Sum.elim ys Ws)))) L.formField)
    (τ : K →ₐ[g.Eb] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K)
    (τf : L.formField →ₐ[kk] MvPowerSeries (Fin (r + 1) ⊕ Fin c ⊕ Fin d) L.formField)
    (h0 : ∀ f, constantCoeff (τ f) = f)
    (hTe : ∀ i, τ (e i) = C (e i) * (1 + C 1 * X (Sum.inl i)))
    (hTy : ∀ i, τ (y i) = C (y i) + C 1 * X (Sum.inr (Sum.inl i)))
    (hTW : ∀ i, τ (W i) = C (W i) + C 1 * X (Sum.inr (Sum.inr i)))
    (h0f : ∀ f, constantCoeff (τf f) = f)
    (hFe : ∀ i, τf (es i) = C (es i) * (1 + C 1 * X (Sum.inl i)))
    (hFy : ∀ i, τf (ys i) = C (ys i) + C 1 * X (Sum.inr (Sum.inl i)))
    (hFW : ∀ i, τf (Ws i) = C (Ws i) + C 1 * X (Sum.inr (Sum.inr i)))
    (x : L.formField) (N' : (Fin r ⊕ Fin c ⊕ Fin d) →₀ ℕ) :
    L.incl (coeff (Finsupp.embDomain (indexCastSuccEmbedding r c d) N') (τf x)) = coeff N' (τ (L.incl x)) := by
  let a : L.formField →+* MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K := τ.toRingHom.comp L.incl
  let b : L.formField →+* MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K :=
    (MvPowerSeries.map L.incl).comp ((killCompl (R := L.formField) (indexCastSuccEmbedding r c d)).toRingHom.comp τf.toRingHom)
  have ha : ∀ z, a z = τ (L.incl z) := fun _ => rfl
  have hb : ∀ z, b z = MvPowerSeries.map L.incl (killCompl (indexCastSuccEmbedding r c d) (τf z)) := fun _ => rfl
  have hP : ∀ z ∈ IntermediateField.adjoin kk (Set.range (Sum.elim es (Sum.elim ys Ws))), a z = b z := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rcases i with i | i | i
      · simp only [Sum.elim_inl]
        rw [ha, hb, hFe]
        induction i using Fin.lastCases with
        | last =>
          rw [hlast, τ.commutes, MvPowerSeries.algebraMap_apply]
          simp only [map_mul, map_add, map_one, killCompl_C, killCompl_X_eq_zero (inl_last_notMem_range_indexCastSuccEmbedding r c d), mul_zero, add_zero, mul_one,
            MvPowerSeries.map_C, hlast]
        | cast i =>
          rw [hes, hTe, ← indexCastSuccEmbedding_inl r c d i]
          simp only [map_mul, map_add, map_one, killCompl_C, killCompl_X, MvPowerSeries.map_C, MvPowerSeries.map_X, hes]
      · simp only [Sum.elim_inr, Sum.elim_inl]
        rw [ha, hb, hFy, hys, hTy, ← indexCastSuccEmbedding_inr r c d (Sum.inl i)]
        simp only [map_mul, map_add, map_one, killCompl_C, killCompl_X, MvPowerSeries.map_C, MvPowerSeries.map_X, hys]
      · simp only [Sum.elim_inr]
        rw [ha, hb, hFW, hWs, hTW, ← indexCastSuccEmbedding_inr r c d (Sum.inr i)]
        simp only [map_mul, map_add, map_one, killCompl_C, killCompl_X, MvPowerSeries.map_C, MvPowerSeries.map_X, hWs]
    | algebraMap z =>
      rw [ha, hb, L.compat, τ.commutes, τf.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      simp only [killCompl_C, MvPowerSeries.map_C, L.compat]
    | add z w _ _ hz hw => rw [map_add, map_add, hz, hw]
    | inv z _ hz =>
      by_cases hz0 : z = 0
      · rw [hz0, inv_zero, map_zero, map_zero]
      · have h1 : a z * a z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
        have h2 : b z * b z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
        calc a z⁻¹ = a z⁻¹ * (b z * b z⁻¹) := by rw [h2, mul_one]
          _ = (a z * a z⁻¹) * b z⁻¹ := by rw [← hz]; ring
          _ = b z⁻¹ := by rw [h1, one_mul]
    | mul z w _ _ hz hw => rw [map_mul, map_mul, hz, hw]
  have hab : a = b := by
    refine EtaleDescent.ringHom_ext_of_formallyUnramified (algebraMap (IntermediateField.adjoin kk (Set.range (Sum.elim es (Sum.elim ys Ws)))) L.formField)
      (RingHom.formallyUnramified_algebraMap.2 (Algebra.FormallyUnramified.of_isSeparable _ _)) a b ?_ ?_
    · ext1 z
      exact hP z z.2
    · intro z
      rw [ha, hb, h0, ← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map, coeff_killCompl, Finsupp.embDomain_zero,
        coeff_zero_eq_constantCoeff_apply, h0f]
  have := congrArg (coeff N') (RingHom.congr_fun hab x)
  rw [ha, hb, MvPowerSeries.coeff_map, coeff_killCompl] at this
  exact this.symm

end Desingularization.SemistableReduction.LevelSubrings
