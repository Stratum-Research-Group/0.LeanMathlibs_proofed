import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateDefs
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.OrderGeIdeal
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem inclusion_coeff_taylorMap_eq_coeff {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) {r c d : ℕ}
    (e : Fin r → K) (es : Fin r → L.FormField) (hes : ∀ i, L.incl (es i) = e i)
    (y : Fin c → K) (ys : Fin c → L.FormField) (hys : ∀ i, L.incl (ys i) = y i)
    (W : Fin d → K) (Ws : Fin d → L.FormField) (hWs : ∀ i, L.incl (Ws i) = W i)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin L.E (Set.range (Sum.elim es (Sum.elim ys Ws)))) L.FormField)
    (τ : K →ₐ[g.Eb] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K)
    (τ' : L.FormField →ₐ[L.E] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) L.FormField)
    (h0 : ∀ f, constantCoeff (τ f) = f)
    (hTe : ∀ i, τ (e i) = C (e i) * (1 + C 1 * X (Sum.inl i)))
    (hTy : ∀ i, τ (y i) = C (y i) + C 1 * X (Sum.inr (Sum.inl i)))
    (hTW : ∀ i, τ (W i) = C (W i) + C 1 * X (Sum.inr (Sum.inr i)))
    (h0f : ∀ f, constantCoeff (τ' f) = f)
    (hFe : ∀ i, τ' (es i) = C (es i) * (1 + C 1 * X (Sum.inl i)))
    (hFy : ∀ i, τ' (ys i) = C (ys i) + C 1 * X (Sum.inr (Sum.inl i)))
    (hFW : ∀ i, τ' (Ws i) = C (Ws i) + C 1 * X (Sum.inr (Sum.inr i)))
    (x : L.FormField) (N : (Fin r ⊕ Fin c ⊕ Fin d) →₀ ℕ) :
    L.incl (coeff N (τ' x)) = coeff N (τ (L.incl x)) := by
  let a : L.FormField →+* MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K := τ.toRingHom.comp L.incl
  let b : L.FormField →+* MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K := (MvPowerSeries.map L.incl).comp τ'.toRingHom
  have ha : ∀ z, a z = τ (L.incl z) := fun _ => rfl
  have hb : ∀ z, b z = MvPowerSeries.map L.incl (τ' z) := fun _ => rfl
  have hP : ∀ z ∈ IntermediateField.adjoin L.E (Set.range (Sum.elim es (Sum.elim ys Ws))), a z = b z := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      rcases i with i | i | i
      · simp only [Sum.elim_inl]
        rw [ha, hb, hFe, hes, hTe]
        simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, hes]
      · simp only [Sum.elim_inr, Sum.elim_inl]
        rw [ha, hb, hFy, hys, hTy]
        simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, hys]
      · simp only [Sum.elim_inr]
        rw [ha, hb, hFW, hWs, hTW]
        simp only [map_mul, map_add, map_one, MvPowerSeries.map_C, MvPowerSeries.map_X, hWs]
    | algebraMap z =>
      rw [ha, hb, L.compat, τ.commutes, τ'.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
      simp only [MvPowerSeries.map_C, L.compat]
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
    refine EtaleDescent.ringHom_ext_of_formallyUnramified (algebraMap (IntermediateField.adjoin L.E (Set.range (Sum.elim es (Sum.elim ys Ws)))) L.FormField)
      (RingHom.formallyUnramified_algebraMap.2 (Algebra.FormallyUnramified.of_isSeparable _ _)) a b ?_ ?_
    · ext1 z
      exact hP z z.2
    · intro z
      rw [ha, hb, h0, ← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply, h0f]
  have := congrArg (coeff N) (RingHom.congr_fun hab x)
  rw [ha, hb, MvPowerSeries.coeff_map] at this
  exact this.symm

theorem taylorMapCoeffRestriction : TaylorMapCoeffRestriction.{u} := by
  intro kk _ g K _ _ L r c d r' c' d' hr hc hd e es hes y ys hys W Ws hWs hsep τ τ' h0 hTe hTy hTW h0f hFe hFy hFW x N
  subst hr hc hd
  have hE : Equiv.sumCongr (finCongr (rfl : r' = r')) (Equiv.sumCongr (finCongr (rfl : c' = c')) (finCongr (rfl : d' = d'))) =
      Equiv.refl (Fin r' ⊕ Fin c' ⊕ Fin d') := by
    ext i
    rcases i with i | i | i <;> rfl
  rw [hE, Finsupp.equivMapDomain_refl]
  exact inclusion_coeff_taylorMap_eq_coeff L (fun i => (e i : K)) (fun i => (es i : L.FormField)) hes y ys hys W Ws hWs hsep τ τ' h0 hTe hTy hTW h0f hFe hFy hFW x N

end Desingularization.SemistableReduction.LevelIdeals
