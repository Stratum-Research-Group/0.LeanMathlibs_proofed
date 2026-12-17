import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SubstitutionNormBound
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormMultiplicative
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {σ : Type} {E : Type u} [NormedField E]

theorem supNorm_map_pow (φ : E →+* E) (q : ℕ) (hφ : ∀ x, ‖φ x‖ = ‖x‖ ^ q) {G : MvPowerSeries σ E}
    (hG : IsBounded G) : IsBounded (map φ G) ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (map φ G) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G ^ q := by
  have hc : ∀ I, ‖coeff I (map φ G)‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G ^ q := fun I => by
    rw [coeff_map, hφ]
    exact pow_le_pow_left₀ (norm_nonneg _) (SeriesComposition.norm_coeff_le_supNorm hG I) q
  have hb : IsBounded (map φ G) := ⟨_, hc⟩
  refine ⟨hb, le_antisymm (SeriesComposition.supNorm_le (pow_nonneg (SeriesComposition.supNorm_nonneg G) q) hc) ?_⟩
  refine le_of_forall_lt fun c hc' => ?_
  rcases lt_or_ge c 0 with h0 | h0
  · exact h0.trans_le (SeriesComposition.supNorm_nonneg _)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    rw [pow_zero] at hc'
    have h1 : ∀ I, ‖coeff I (map φ G)‖ = 1 := fun I => by rw [coeff_map, hφ, pow_zero]
    calc c < 1 := hc'
      _ = ‖coeff 0 (map φ G)‖ := (h1 0).symm
      _ ≤ _ := SeriesComposition.norm_coeff_le_supNorm hb 0
  · have hroot : c ^ (1 / (q : ℝ)) < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm G := by
      have := Real.rpow_lt_rpow h0 hc' (by positivity : (0 : ℝ) < 1 / (q : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (SeriesComposition.supNorm_nonneg G),
        mul_one_div_cancel (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0), Real.rpow_one] at this
    obtain ⟨I, hI⟩ := SeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hG hroot
    have h2 : c < ‖coeff I G‖ ^ q := by
      have := pow_lt_pow_left₀ hI (Real.rpow_nonneg h0 _) hq.ne'
      rwa [← Real.rpow_natCast, ← Real.rpow_mul h0,
        one_div_mul_cancel (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0), Real.rpow_one] at this
    calc c < ‖coeff I G‖ ^ q := h2
      _ = ‖coeff I (map φ G)‖ := by rw [coeff_map, hφ]
      _ ≤ _ := SeriesComposition.norm_coeff_le_supNorm hb I
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E} {Y : TowerLayer L}

theorem subst_sum_smul {σ τ : Type} {R : Type u} [CommRing R] {a : σ → MvPowerSeries τ R}
    (ha : HasSubst a) {r : ℕ} (c : Fin r → R) (F : Fin r → MvPowerSeries σ R) :
    subst a (∑ s, c s • F s) = ∑ s, c s • subst a (F s) := by
  have := map_sum (substAlgHom (R := R) ha) (fun s => c s • F s) Finset.univ
  simpa only [map_smul, substAlgHom_apply] using this

theorem hull_coeff_le {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : NormalHull η M B₀ m) (h : M) (I) :
    ‖coeff I (H.ex h)‖ ≤ ‖η h‖ := by
  by_cases h0 : h = 0
  · subst h0; simp
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
  · exact (H.cls h h0 I hI).le

theorem hull_sum_bounded {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [IsUltrametricDist Q]
    [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : NormalHull η M B₀ m) {r : ℕ}
    (c : Fin r → Q) (h : Fin r → M) : IsBounded (∑ s, c s • H.ex (h s)) :=
  SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hull_coeff_le H (h s)⟩

theorem supNorm_baseChange {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : NormalHull η M B₀ m)
    {Ψ : M →ₐ[k] series m Q} (hov : LiesOver H Ψ) {r : ℕ} (c : Fin r → Q) (h : Fin r → M) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Ψ (h s)) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨c0, hc0, hc00, hc0e⟩ := hov
  have := supNorm_subst_algEquiv hc0 hc00 (hull_sum_bounded H c h)
  rw [subst_sum_smul (hasSubst_of_constantCoeff_zero hc00)] at this
  simpa only [hc0e] using this
end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.LayerInduction
