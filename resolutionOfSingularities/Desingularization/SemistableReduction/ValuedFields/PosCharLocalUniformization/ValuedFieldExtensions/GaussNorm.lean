import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorCokernel
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension
open Desingularization.SemistableReduction.RegularModels.GeometricFields

theorem coeff_mul_C {κ : Type u} [Field κ] (x : HahnSeriesField κ) (b : κ) (γ : ℝ) :
    (x * HahnSeriesField.CoefficientField b).coeff γ = x.coeff γ * b :=
  HahnSeries.coeff_mul_single_zero (x := (x : HahnSeries ℝ κ)) (r := b) (a := γ)

noncomputable def coeff {κ : Type u} [Field κ] (γ : ℝ) : HahnSeriesField κ →+ κ where
  toFun x := x.coeff γ
  map_zero' := HahnSeriesField.coeff_zero γ
  map_add' x y := HahnSeriesField.coeff_add x y γ

theorem gaussNorm_le {κ₀ κ₁ T : Type u} [Field κ₀] [Field κ₁] [Algebra κ₀ κ₁] (y : T → κ₁)
    (hy : AlgebraicIndependent κ₀ y) (F : MvPolynomial T (HahnSeriesField κ₀)) (d : T →₀ ℕ) :
    ‖F.coeff d‖ ≤ ‖MvPolynomial.eval₂ (HahnSeriesField.map (algebraMap κ₀ κ₁)) (fun t => HahnSeriesField.CoefficientField (y t)) F‖ := by
  classical
  by_cases hd : F.coeff d = 0
  · rw [hd, norm_zero]; exact norm_nonneg _
  have hne : F.support.Nonempty := ⟨d, MvPolynomial.mem_support_iff.2 hd⟩
  obtain ⟨e₀, he₀, hγe⟩ := Finset.exists_mem_eq_inf' hne (fun e => (F.coeff e).order)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = (F.coeff e₀).order := ⟨_, rfl⟩
  have hmin : ∀ e ∈ F.support, γ ≤ (F.coeff e).order := fun e he => by
    rw [hγ, ← hγe]; exact Finset.inf'_le _ he
  obtain ⟨F', hF'⟩ : ∃ F' : MvPolynomial T κ₀,
      F' = ∑ e ∈ F.support, MvPolynomial.monomial e ((F.coeff e).coeff γ) := ⟨_, rfl⟩
  have hF'0 : F' ≠ 0 := fun h => by
    have h1 : F'.coeff e₀ = (F.coeff e₀).coeff γ := by
      rw [hF', MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' F.support e₀ (fun e => (F.coeff e).coeff γ), if_pos he₀]
    rw [h, MvPolynomial.coeff_zero_apply, hγ] at h1
    exact HahnSeriesField.coeff_order_ne_zero (MvPolynomial.mem_support_iff.1 he₀) h1.symm
  have hval : (MvPolynomial.eval₂ (HahnSeriesField.map (algebraMap κ₀ κ₁)) (fun t => HahnSeriesField.CoefficientField (y t)) F).coeff γ =
      MvPolynomial.aeval y F' := by
    rw [MvPolynomial.eval₂_eq, hF', map_sum]
    change coeff γ (∑ _ ∈ _, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod]
    change (_ * _ : HahnSeriesField κ₁).coeff _ = _
    rw [show (∏ i ∈ s.support, HahnSeriesField.CoefficientField (y i) ^ s i) = HahnSeriesField.CoefficientField (∏ i ∈ s.support, y i ^ s i) by
      simp only [map_prod, map_pow], coeff_mul_C, HahnSeriesField.coeff_map]
  have hV : (MvPolynomial.eval₂ (HahnSeriesField.map (algebraMap κ₀ κ₁)) (fun t => HahnSeriesField.CoefficientField (y t)) F).coeff γ ≠ 0 := by
    rw [hval]
    exact fun h => hF'0 (hy (by rw [h, map_zero]))
  calc ‖F.coeff d‖ = Real.exp (-(F.coeff d).order) := HahnSeriesField.norm_of_ne_zero hd
    _ ≤ Real.exp (-γ) :=
        Real.exp_le_exp.2 (neg_le_neg (hmin d (MvPolynomial.mem_support_iff.2 hd)))
    _ ≤ _ := HahnSeriesField.exp_le_norm_of_coeff_ne_zero hV

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension
