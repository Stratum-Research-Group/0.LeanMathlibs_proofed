import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MonomialSubstitution
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {E P : Type u} [NormedField E] [NormedField P] {n : ℕ}

lemma hasBoundedCoeffs_substitution (ι : E →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : E →+* MvPowerSeries (Fin n) E)
    (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (y : E) : IsBounded (map ι (T y)) :=
  ⟨‖y‖, fun I => by rw [coeff_map, hι]; exact hle y I⟩

lemma supNorm_substitution_le (ι : E →+* P) (hι : ∀ x, ‖ι x‖ = ‖x‖) (T : E →+* MvPowerSeries (Fin n) E)
    (hle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (y : E) : supNorm (map ι (T y)) ≤ ‖y‖ :=
  supNorm_le (norm_nonneg _) fun I => by rw [coeff_map, hι]; exact hle y I

variable [IsUltrametricDist P] [CompleteSpace P]

noncomputable def deckToGalois (ι : E →+* P) (T : E →+* MvPowerSeries (Fin n) E) {a : Fin n → P}
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ y, IsBounded (map ι (T y))) : E →+* P where
  toFun y := evalAt a (map ι (T y))
  map_one' := by simp only [map_one]; exact eval_one a
  map_mul' x y := by simp only [map_mul]; exact eval_mul ha (hb x) (hb y)
  map_zero' := by simp only [map_zero]; exact eval_zero a
  map_add' x y := by simp only [map_add]; exact eval_add ha (hb x) (hb y)

lemma substitution_apply (ι : E →+* P) (T : E →+* MvPowerSeries (Fin n) E) {a : Fin n → P}
    (ha : ∀ i, ‖a i‖ < 1) (hb : ∀ y, IsBounded (map ι (T y))) (y : E) :
    deckToGalois ι T ha hb y = evalAt a (map ι (T y)) := rfl

lemma coeff_comp_substitution (ι : E →+* P) (T : E →+* MvPowerSeries (Fin n) E)
    (hiter : ∀ x J K, coeff K (T (coeff J (T x))) =
      (∏ s, ((J s + K s).choose (K s) : E)) * coeff (J + K) (T x))
    (a : Fin n → P) (x : E) (J : Fin n →₀ ℕ) :
    coeff J (GlobalFrames.comparison (recenter a) (map ι (T x))) = evalAt a (map ι (T (coeff J (T x)))) := by
  classical
  rw [coeff_comp, eval_eq_tsum]
  simp_rw [coeff_monomial_substitution, coeff_map, hiter]
  set f : (Fin n →₀ ℕ) → P :=
    fun I => ι (coeff I (T x)) * ∏ m, ((I m).choose (J m) : P) * a m ^ (I m - J m) with hf
  have hsupp : Function.support f ⊆ Set.range (fun K => J + K) := by
    intro I hI
    refine ⟨I - J, ?_⟩
    have hle' : J ≤ I := Finsupp.le_def.2 fun m => by
      by_contra h
      push Not at h
      apply hI
      simp only [hf]
      rw [Finset.prod_eq_zero (Finset.mem_univ m)
        (by rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]), mul_zero]
    exact add_tsub_cancel_of_le hle'
  rw [← (add_right_injective J).tsum_eq hsupp]
  refine tsum_congr fun K => ?_
  have e1 : ∀ m, ((J m + K m).choose (J m) : P) = ((J m + K m).choose (K m) : P) := fun m => by
    rw [Nat.choose_symm_add]
  simp only [hf, Finsupp.coe_add, Pi.add_apply, Nat.add_sub_cancel_left, map_mul, map_prod,
    map_natCast, e1, Finset.prod_mul_distrib]
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.monomial, Finsupp.prod_fintype _ _ (fun m => pow_zero _)]
  ring

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
