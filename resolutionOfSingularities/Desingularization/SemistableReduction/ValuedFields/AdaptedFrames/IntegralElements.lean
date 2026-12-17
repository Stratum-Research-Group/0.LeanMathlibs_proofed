import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TruncatedTaylor
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_add_lt_one {a b : R} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)

lemma norm_sub_lt_one {a b : R} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact norm_add_lt_one ha (by rwa [norm_neg])

lemma norm_mul_lt_one {a b : R} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 :=
  lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg a, norm_nonneg b])

lemma norm_mul_lt_one_of_norm_le_one {a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 :=
  lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg a, norm_nonneg b])

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma isIntegral_one : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (1 : series j P) := fun I => by
  classical
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

lemma isIntegral_add {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_neg {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (-f) := fun I => by
  rw [map_neg, norm_neg]
  exact hf I

lemma isIntegral_mul {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f * g) := fun I => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

def integralStalk : Subring U.O where
  carrier := {f | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f : series j P)}
  one_mem' := isIntegral_one
  mul_mem' := fun ha hb => isIntegral_mul ha hb
  zero_mem' := fun I => by simp
  add_mem' := fun ha hb => isIntegral_add ha hb
  neg_mem' := fun ha => isIntegral_neg ha

lemma isIntegral_of_supNorm {f : U.O} (hf : supNorm (f : series j P) ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f : series j P) :=
  fun I => (norm_coeff_le_supNorm (isBounded_of_integers U f) I).trans hf

def algebraVariable (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma norm_prod_le_one {M : ℕ} (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (I : Fin M →₀ ℕ) :
    ‖I.prod fun m e => x m ^ e‖ ≤ 1 := by
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx m)

lemma coe_eval₂_fieldInclusion (G : MvPolynomial (Fin U.M) U.K') :
    ((MvPolynomial.eval₂ (fieldInclusion U) (algebraVariable U) G : U.AA) : P) =
      MvPolynomial.eval₂ U.K'.subtype U.x G := by
  have := MvPolynomial.map_eval₂Hom (fieldInclusion U) (algebraVariable U) U.AA.subtype G
  simp only [MvPolynomial.coe_eval₂Hom] at this
  rw [← Subring.coe_subtype, this]
  rfl

lemma exists_approximation (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) : ∃ G : MvPolynomial (Fin U.M) U.K',
    (∀ α, ‖((G.coeff α : U.K') : P)‖ ≤ 1) ∧
    ‖(y : P) - (MvPolynomial.eval₂ (fieldInclusion U) (algebraVariable U) G : U.AA)‖ < 1 := by
  classical
  obtain ⟨c, hr, hc, hev⟩ := U.aff.2.2.2 y y.2
  let t : (Fin U.M →₀ ℕ) → P := fun I => MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e
  have hsum : evalAt U.x c = ∑' I, t I := rfl
  by_cases hs : Summable t
  · have hfin := hr (1 / 2) (by norm_num)
    let T := hfin.toFinset
    let G : MvPolynomial (Fin U.M) U.K' :=
      ∑ I ∈ T, MvPolynomial.monomial I ⟨MvPowerSeries.coeff I c, (hc I).1⟩
    refine ⟨G, fun α => ?_, ?_⟩
    · simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact (hc α).2.trans hy
      · simp
    · rw [coe_eval₂_fieldInclusion]
      have hG : MvPolynomial.eval₂ U.K'.subtype U.x G = ∑ I ∈ T, t I := by
        simp only [G, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]; rfl
      rw [hG, ← hev, hsum, ← hs.sum_add_tsum_compl (s := T), add_sub_cancel_left]
      refine lt_of_le_of_lt (norm_tsum_le_of_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
      have hI : (I : Fin U.M →₀ ℕ) ∉ T := I.2
      simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
      simp only [t, norm_mul]
      calc _ ≤ 1 / 2 * 1 := mul_le_mul hI.le (norm_prod_le_one _ (fun a => (U.aff.1 a).2) _)
              (norm_nonneg _) (by norm_num)
        _ = 1 / 2 := mul_one _
  · refine ⟨0, fun α => by simp, ?_⟩
    have : (y : P) = 0 := by rw [← hev, hsum, tsum_eq_zero_of_not_summable hs]
    simp [this]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.StabilizerSubstitution
