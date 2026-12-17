import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrthonormalReduction
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma reduction_eq_of_coeff (Gp : MvPolynomial (Fin U.M) U.K') (Gb : MvPolynomial (Fin U.M) (residue U.K'))
    (h : ∀ γ, ‖Gp.coeff γ‖ ≤ 1 ∧ restrictScalars (Gp.coeff γ) = Gb.coeff γ) :
    reduction (Gp : MvPowerSeries (Fin U.M) U.K') Gb := fun γ =>
  ⟨⟨_, mem_valuationSubring.2 (h γ).1⟩, by rw [MvPolynomial.coeff_coe], by rw [← residue_coe]; exact (h γ).2⟩

lemma norm_eval_lt (Gp : MvPolynomial (Fin U.M) U.K') (h : ∀ γ, ‖Gp.coeff γ‖ < 1) :
    ‖evalAtField U.K' U.x Gp‖ < 1 := by
  rw [evalAtField, eval₂_eq]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul]
  have h2 : ‖∏ i ∈ d.support, U.x i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (U.aff.1 a).2
  calc ‖U.K'.subtype (Gp.coeff d)‖ * ‖∏ i ∈ d.support, U.x i ^ d i‖ ≤ ‖U.K'.subtype (Gp.coeff d)‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact h d

theorem congr_monomial {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (β : Fin U.M →₀ ℕ)
    (hβ : maximalIdealQuotient U β ∈ Submodule.span (residue U.K') (Set.range fun i => maximalIdealQuotient U (e i))) :
    ∃ c : ι → U.K', (∀ i, ‖c i‖ ≤ 1) ∧
      ‖(variableMod U β : P) - ∑ i, (c i : P) * (variableMod U (e i) : P)‖ < 1 ∧
      MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (restrictScalars (c i)) ∈ U.I := by
  classical
  obtain ⟨cb, hcb⟩ := (Submodule.mem_span_range_iff_exists_fun (residue U.K')).1 hβ
  choose c hc1 hc2 using fun i => map_surjective (cb i)
  refine ⟨c, hc1, ?_, ?_⟩
  swap
  · rw [← Submodule.restrictScalars_mem (residue U.K'), ← Submodule.Quotient.mk_eq_zero,
      ← Submodule.mkQ_apply, _root_.map_sub, mkQ_sum]
    simp only [hc2, hcb]
    exact sub_eq_zero.2 rfl
  set Gb : MvPolynomial (Fin U.M) (residue U.K') := MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (restrictScalars (c i))
  have hI : Gb ∈ U.I := by
    rw [← Submodule.restrictScalars_mem (residue U.K'), ← Submodule.Quotient.mk_eq_zero,
      ← Submodule.mkQ_apply, _root_.map_sub, mkQ_sum]
    simp only [hc2, hcb]
    exact sub_eq_zero.2 rfl
  set Gp : MvPolynomial (Fin U.M) U.K' := MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (c i)
  have hcoef : ∀ γ, ‖Gp.coeff γ‖ ≤ 1 ∧ restrictScalars (Gp.coeff γ) = Gb.coeff γ := by
    intro γ
    have hs : ∀ i ∈ Finset.univ, ‖(MvPolynomial.monomial (e i) (c i) : MvPolynomial (Fin U.M) U.K').coeff γ‖ ≤ 1 :=
      fun i _ => by rw [coeff_monomial]; split_ifs; exacts [hc1 i, by simp]
    have hm : ‖(MvPolynomial.monomial β (1 : U.K')).coeff γ‖ ≤ 1 := by rw [coeff_monomial]; split_ifs <;> simp
    have hsum := norm_sum_le_one _ _ hs
    simp only [Gp, Gb, AddMonoidAlgebra.coeff_sub_apply, coeff_sum] at hsum ⊢
    refine ⟨?_, ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hm (by rw [norm_neg]; exact hsum))
    · rw [map_sub hm hsum, map_sum _ _ hs]
      congr 1
      · rw [coeff_monomial, coeff_monomial]; split_ifs; exacts [residue_one, map_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_monomial, coeff_monomial]; split_ifs; exacts [rfl, map_zero]
  obtain ⟨G₁, hG₁, hlt⟩ := (U.I_eq Gb).1 hI
  have hdiff : ‖evalAtField U.K' U.x (Gp - G₁)‖ < 1 := by
    refine norm_eval_lt U _ fun γ => ?_
    obtain ⟨a, ha1, ha2⟩ := reduction_eq_of_coeff U Gp Gb hcoef γ
    obtain ⟨b, hb1, hb2⟩ := hG₁ γ
    rw [MvPolynomial.coeff_coe] at ha1 hb1
    have hab : IsLocalRing.residue _ (a - b) = 0 := by rw [_root_.map_sub, ha2, hb2, sub_self]
    rw [residue_eq_zero_iff_norm_lt_one] at hab
    rw [AddMonoidAlgebra.coeff_sub_apply, ← ha1, ← hb1]
    exact hab
  have hsub : evalAtField U.K' U.x (Gp - G₁) = evalAtField U.K' U.x Gp - evalAtField U.K' U.x G₁ := by
    simp only [evalAtField]; exact _root_.map_sub (eval₂Hom U.K'.subtype U.x) Gp G₁
  have hGp : ‖evalAtField U.K' U.x Gp‖ < 1 := by
    have e : evalAtField U.K' U.x Gp = evalAtField U.K' U.x (Gp - G₁) + evalAtField U.K' U.x G₁ := by rw [hsub]; ring
    rw [e]; exact norm_add_lt_one hdiff hlt
  have e2 : evalAtField U.K' U.x Gp = (variableMod U β : P) - ∑ i, (c i : P) * (variableMod U (e i) : P) := by
    have hs2 : evalAtField U.K' U.x Gp = evalAtField U.K' U.x (MvPolynomial.monomial β 1) -
        evalAtField U.K' U.x (∑ i, MvPolynomial.monomial (e i) (c i)) := by
      simp only [Gp, evalAtField]; exact _root_.map_sub (eval₂Hom U.K'.subtype U.x) _ _
    rw [hs2, eval_sum, eval_monomial]
    simp_rw [eval_monomial]
    simp
  rw [← e2]; exact hGp

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
