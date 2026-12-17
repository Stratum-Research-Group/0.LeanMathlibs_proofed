import Desingularization.SemistableReduction.LevelSubgroups.MonomialClasses
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma red_of_forall_coeff (Gp : MvPolynomial (Fin U.M) U.K') (Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'))
    (h : ∀ γ, ‖Gp.coeff γ‖ ≤ 1 ∧ residue (Gp.coeff γ) = Gb.coeff γ) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (Gp : MvPowerSeries (Fin U.M) U.K') Gb := fun γ =>
  ⟨⟨_, mem_valuationSubring_iff.2 (h γ).1⟩, by rw [MvPolynomial.coeff_coe], by rw [← residue_coe]; exact (h γ).2⟩

lemma norm_evalCoeffField_lt_one (Gp : MvPolynomial (Fin U.M) U.K') (h : ∀ γ, ‖Gp.coeff γ‖ < 1) :
    ‖evalCoeffField U.K' U.x Gp‖ < 1 := by
  rw [evalCoeffField, eval₂_eq]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  rw [norm_mul]
  have h2 : ‖∏ i ∈ d.support, U.x i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (U.aff.1 a).2
  calc ‖U.K'.subtype (Gp.coeff d)‖ * ‖∏ i ∈ d.support, U.x i ^ d i‖ ≤ ‖U.K'.subtype (Gp.coeff d)‖ * 1 :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact h d

theorem exists_coeff_approx_of_monomialClass_mem_span {ι : Type*} [Fintype ι] (e : ι → (Fin U.M →₀ ℕ)) (β : Fin U.M →₀ ℕ)
    (hβ : monomialClass U β ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') (Set.range fun i => monomialClass U (e i))) :
    ∃ c : ι → U.K', (∀ i, ‖c i‖ ≤ 1) ∧
      ‖(coordMonomialAffine U β : P) - ∑ i, (c i : P) * (coordMonomialAffine U (e i) : P)‖ < 1 ∧
      MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (residue (c i)) ∈ U.I := by
  classical
  obtain ⟨cb, hcb⟩ := (Submodule.mem_span_range_iff_exists_fun (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')).1 hβ
  choose c hc1 hc2 using fun i => exists_residue_eq (cb i)
  refine ⟨c, hc1, ?_, ?_⟩
  swap
  · rw [← Submodule.restrictScalars_mem (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'), ← Submodule.Quotient.mk_eq_zero,
      ← Submodule.mkQ_apply, map_sub, mkQ_sum_monomial]
    simp only [hc2, hcb]
    exact sub_eq_zero.2 rfl
  set Gb : MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') := MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (residue (c i))
  have hI : Gb ∈ U.I := by
    rw [← Submodule.restrictScalars_mem (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K'), ← Submodule.Quotient.mk_eq_zero,
      ← Submodule.mkQ_apply, map_sub, mkQ_sum_monomial]
    simp only [hc2, hcb]
    exact sub_eq_zero.2 rfl
  set Gp : MvPolynomial (Fin U.M) U.K' := MvPolynomial.monomial β 1 - ∑ i, MvPolynomial.monomial (e i) (c i)
  have hcoef : ∀ γ, ‖Gp.coeff γ‖ ≤ 1 ∧ residue (Gp.coeff γ) = Gb.coeff γ := by
    intro γ
    have hs : ∀ i ∈ Finset.univ, ‖(MvPolynomial.monomial (e i) (c i) : MvPolynomial (Fin U.M) U.K').coeff γ‖ ≤ 1 :=
      fun i _ => by rw [coeff_monomial]; split_ifs; exacts [hc1 i, by simp]
    have hm : ‖(MvPolynomial.monomial β (1 : U.K')).coeff γ‖ ≤ 1 := by rw [coeff_monomial]; split_ifs <;> simp
    have hsum := norm_sum_le_one _ _ hs
    simp only [Gp, Gb, AddMonoidAlgebra.coeff_sub_apply, coeff_sum] at hsum ⊢
    refine ⟨?_, ?_⟩
    · rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hm (by rw [norm_neg]; exact hsum))
    · rw [residue_sub hm hsum, residue_sum _ _ hs]
      congr 1
      · rw [coeff_monomial, coeff_monomial]; split_ifs; exacts [residue_one, residue_zero]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [coeff_monomial, coeff_monomial]; split_ifs; exacts [rfl, residue_zero]
  obtain ⟨G₁, hG₁, hlt⟩ := (U.I_eq Gb).1 hI
  have hdiff : ‖evalCoeffField U.K' U.x (Gp - G₁)‖ < 1 := by
    refine norm_evalCoeffField_lt_one U _ fun γ => ?_
    obtain ⟨a, ha1, ha2⟩ := red_of_forall_coeff U Gp Gb hcoef γ
    obtain ⟨b, hb1, hb2⟩ := hG₁ γ
    rw [MvPolynomial.coeff_coe] at ha1 hb1
    have hab : IsLocalRing.residue _ (a - b) = 0 := by rw [map_sub, ha2, hb2, sub_self]
    rw [isLocalRing_residue_eq_zero_iff] at hab
    rw [AddMonoidAlgebra.coeff_sub_apply, ← ha1, ← hb1]
    exact hab
  have hsub : evalCoeffField U.K' U.x (Gp - G₁) = evalCoeffField U.K' U.x Gp - evalCoeffField U.K' U.x G₁ := by
    simp only [evalCoeffField]; exact map_sub (eval₂Hom U.K'.subtype U.x) Gp G₁
  have hGp : ‖evalCoeffField U.K' U.x Gp‖ < 1 := by
    have e : evalCoeffField U.K' U.x Gp = evalCoeffField U.K' U.x (Gp - G₁) + evalCoeffField U.K' U.x G₁ := by rw [hsub]; ring
    rw [e]; exact norm_add_lt_one hdiff hlt
  have e2 : evalCoeffField U.K' U.x Gp = (coordMonomialAffine U β : P) - ∑ i, (c i : P) * (coordMonomialAffine U (e i) : P) := by
    have hs2 : evalCoeffField U.K' U.x Gp = evalCoeffField U.K' U.x (MvPolynomial.monomial β 1) -
        evalCoeffField U.K' U.x (∑ i, MvPolynomial.monomial (e i) (c i)) := by
      simp only [Gp, evalCoeffField]; exact map_sub (eval₂Hom U.K'.subtype U.x) _ _
    rw [hs2, evalCoeffField_sum, evalCoeffField_monomial]
    simp_rw [evalCoeffField_monomial]
    simp
  rw [← e2]; exact hGp

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
