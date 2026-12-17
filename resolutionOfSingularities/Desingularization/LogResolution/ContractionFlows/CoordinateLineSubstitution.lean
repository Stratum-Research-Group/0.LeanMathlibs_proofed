import Desingularization.ReductionOrder.TaylorExpansion
import Desingularization.CompleteValuedFields.WeightedCoeffBound
import Desingularization.LogResolution.IsometricExtensions.TaylorCoefficientBounds
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
open MvPowerSeries

section
variable {R : Type*} [CommRing R]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {σ τ : Type*} [Fintype σ] {a : σ → MvPowerSeries τ R}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  rw [constantCoeff_subst (hasSubst_of_constantCoeff_zero ha0), finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [map_pow, ha0 i, zero_pow hi]), smul_zero]

lemma subst_X {σ : Type*} (f : MvPowerSeries σ R) : subst (X : σ → MvPowerSeries σ R) f = f := by
  rw [subst_self]; rfl

lemma eq_of_subst_eq_of_rightInverse {n : ℕ} {τ : Type*} {E D : Fin n → MvPowerSeries (Fin n) R}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hDE : ∀ i, subst (R := R) E (D i) = X i)
    {w w' : Fin n → MvPowerSeries τ R} (hw : ∀ i, constantCoeff (w i) = 0)
    (hw' : ∀ i, constantCoeff (w' i) = 0) (h : ∀ m, subst (R := R) w (E m) = subst (R := R) w' (E m)) :
    w = w' := by
  funext i
  have hsE := hasSubst_of_constantCoeff_zero hE0
  have hsw := hasSubst_of_constantCoeff_zero hw
  have hsw' := hasSubst_of_constantCoeff_zero hw'
  rw [← MvPowerSeries.subst_X (R := R) hsw i, ← MvPowerSeries.subst_X (R := R) hsw' i, ← hDE i, subst_comp_subst_apply hsE hsw,
    subst_comp_subst_apply hsE hsw', funext h]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma eq_C_of_forall_exists_pow_pow_eq {σ : Type*} {p : ℕ} [hp : Fact p.Prime] [CharP E p] (T : E →+* MvPowerSeries σ E)
    (hT : ∀ x, constantCoeff (T x) = x) (x : E) (hx : ∀ N, ∃ y, y ^ p ^ N = x) : T x = C x := by
  have := Desingularization.NilpotentDerivations.TaylorFlow.charP_mvPowerSeries (τ := σ) (R := E) p
  ext K
  obtain ⟨y, hy⟩ := hx K.degree
  have h1 : Desingularization.NilpotentDerivations.TaylorFlow.HasOrderGE 1 (T y - C y) := Desingularization.NilpotentDerivations.TaylorFlow.hasOrderGE_one_iff.2 (by rw [map_sub, hT, constantCoeff_C, sub_self])
  have h2 : T x - C x = (T y - C y) ^ p ^ K.degree := by
    rw [sub_pow_char_pow, ← map_pow, ← map_pow, hy]
  have h3 := h1.pow (p ^ K.degree)
  rw [one_mul, ← h2] at h3
  have := h3 K (Nat.lt_pow_self hp.out.one_lt)
  rwa [map_sub, sub_eq_zero] at this

noncomputable def axisLine {n : ℕ} (i₀ : Fin n) (c : E) : Fin n → PowerSeries E :=
  fun m => if m = i₀ then PowerSeries.C c * PowerSeries.X else 0

lemma constantCoeff_axisLine {n : ℕ} (i₀ : Fin n) (c : E) (m : Fin n) : constantCoeff (axisLine i₀ c m) = 0 := by
  unfold axisLine; split_ifs
  · rw [map_mul]; exact mul_eq_zero_of_right _ (PowerSeries.constantCoeff_X (R := E))
  · simp

lemma coeff_subst_axisLine {n : ℕ} (i₀ : Fin n) (c : E) (f : MvPowerSeries (Fin n) E) (d : ℕ) :
    PowerSeries.coeff d (subst (axisLine i₀ c) f : PowerSeries E) = coeff (Finsupp.single i₀ d) f * c ^ d := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_axisLine i₀ c)
  have hprod : ∀ K : Fin n →₀ ℕ, (K.prod fun s e => axisLine i₀ c s ^ e) =
      if K = Finsupp.single i₀ (K i₀) then PowerSeries.C (c ^ K i₀) * PowerSeries.X ^ (K i₀) else 0 := by
    intro K
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    split_ifs with hK
    · rw [Finset.prod_eq_single i₀]
      · simp [axisLine, mul_pow]
      · intro b _ hb; rw [hK, Finsupp.single_apply, if_neg (Ne.symm hb), pow_zero]
      · simp
    · obtain ⟨s, hs1, hs2⟩ : ∃ s, s ≠ i₀ ∧ K s ≠ 0 := by
        by_contra h; push Not at h
        exact hK (Finsupp.ext fun s => by
          by_cases hs : s = i₀
          · subst hs; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hs)]; exact h s hs)
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [axisLine, hs1, zero_pow hs2])
  rw [show PowerSeries.coeff d (subst (axisLine i₀ c) f : PowerSeries E) =
      coeff (Finsupp.single () d) (subst (axisLine i₀ c) f) from rfl, coeff_subst hs,
    finsum_eq_single _ (Finsupp.single i₀ d)]
  · rw [hprod, if_pos (by simp), smul_eq_mul, Finsupp.single_eq_same]
    rw [show coeff (Finsupp.single () d) (PowerSeries.C (c ^ d) * PowerSeries.X ^ d : PowerSeries E) =
      PowerSeries.coeff d (PowerSeries.C (c ^ d) * PowerSeries.X ^ d) from rfl, PowerSeries.coeff_C_mul_X_pow,
      if_pos rfl]
  · intro K hK
    rw [hprod]
    split_ifs with h1
    · rw [show coeff (Finsupp.single () d) (PowerSeries.C (c ^ K i₀) * PowerSeries.X ^ (K i₀) : PowerSeries E) =
        PowerSeries.coeff d (PowerSeries.C (c ^ K i₀) * PowerSeries.X ^ (K i₀)) from rfl,
        PowerSeries.coeff_C_mul_X_pow, if_neg, smul_zero]
      intro h2; apply hK; rw [h1, h2]
    · rw [map_zero, smul_zero]

lemma norm_coeff_subst_le {σ : Type} [Fintype σ] [DecidableEq σ] {τ : Type} [DecidableEq τ]
    {a : σ → MvPowerSeries τ E} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha1 : ∀ s e, ‖coeff e (a s)‖ ≤ 1) (f : MvPowerSeries σ E) {C' : ℝ} (hC : 0 ≤ C')
    (hf : ∀ K, ‖coeff K f‖ ≤ C') (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C' := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha0)]
  refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_finsum_le_of_forall_norm_le _ hC fun K => ?_
  rw [norm_smul]
  have hint : FiberSystems.TaylorLevelComponents.CoeffNormLeOne (K.prod fun s e => a s ^ e) :=
    FiberSystems.TaylorLevelComponents.coeffNormLeOne_prod _ _ fun s _ => FiberSystems.TaylorLevelComponents.coeffNormLeOne_pow (fun I => ha1 s I) _
  calc ‖coeff K f‖ * ‖coeff e (K.prod fun s e => a s ^ e)‖ ≤ C' * 1 :=
        mul_le_mul (hf K) (hint e) (norm_nonneg _) hC
    _ = C' := mul_one _

end

end Desingularization.LogResolution.ArtinSchreierFlows.ScaledSystem
