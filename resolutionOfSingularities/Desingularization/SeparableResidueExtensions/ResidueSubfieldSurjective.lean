import Desingularization.SeparableResidueExtensions.BoundedSeriesSubring
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.NilpotentDerivations.PrimitiveElements

open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {A : Type*} [Field A]

lemma eq_algebraMap_of_minpoly_eval_eq_zero {F L : Type*} [Field F] [Field L] [Algebra F L] (θ : L) (hint : IsIntegral F θ)
    (ρ : F) (h : (minpoly F θ).eval ρ = 0) : θ = algebraMap F L ρ := by
  have hdvd : X - C ρ ∣ minpoly F θ := dvd_iff_isRoot.2 h
  have hass := (irreducible_X_sub_C ρ).associated_of_dvd (minpoly.irreducible hint) hdvd
  have heq := eq_of_monic_of_associated (monic_X_sub_C ρ) (minpoly.monic hint) hass
  have key := minpoly.aeval F θ
  rw [← heq, map_sub, aeval_X, aeval_C, sub_eq_zero] at key
  exact key

lemma integralResidueToSubfield_surjective (la : A →+* Q) : Function.Surjective (integralResidueToSubfield la) := by
  rintro ⟨y, a, rfl⟩
  exact ⟨a, rfl⟩

theorem exists_lift_minpoly (la : A →+* Q) (θ : ResidueField Q) (hsep : IsSeparable (residueSubfield la) θ) :
    ∃ f₀ u₀ v₀ : A[X], f₀.Monic ∧ (∀ i, ‖la (f₀.coeff i)‖ ≤ 1) ∧ (∀ i, ‖la (u₀.coeff i)‖ ≤ 1) ∧
      (∀ i, ‖la (v₀.coeff i)‖ ≤ 1) ∧
      (∀ i, ‖la ((u₀ * f₀ + v₀ * derivative f₀ - 1).coeff i)‖ < 1) ∧
      ∀ z : Q, ‖z‖ ≤ 1 → (‖(f₀.map la).eval z‖ < 1 ↔ (minpoly (residueSubfield la) θ).eval₂ (residueSubfield la).subtype (residue z) = 0) := by
  have hint : IsIntegral (residueSubfield la) θ := hsep.isIntegral
  set φ := minpoly (residueSubfield la) θ
  have hl : φ ∈ Polynomial.lifts (integralResidueToSubfield la) :=
    (Polynomial.lifts_iff_coeff_lifts φ).2 fun n => integralResidueToSubfield_surjective la _
  obtain ⟨f', hf'map, -, hf'mon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  obtain ⟨U, V, hUV⟩ : IsCoprime φ (derivative φ) := hsep
  obtain ⟨u', rfl⟩ := Polynomial.map_surjective (integralResidueToSubfield la) (integralResidueToSubfield_surjective la) U
  obtain ⟨v', rfl⟩ := Polynomial.map_surjective (integralResidueToSubfield la) (integralResidueToSubfield_surjective la) V
  refine ⟨f'.map (integralSubring la).subtype, u'.map (integralSubring la).subtype, v'.map (integralSubring la).subtype,
    hf'mon.map _, fun i => by rw [coeff_map]; exact (f'.coeff i).2,
    fun i => by rw [coeff_map]; exact (u'.coeff i).2, fun i => by rw [coeff_map]; exact (v'.coeff i).2,
    fun i => ?_, fun z hz => ?_⟩
  · have e : u'.map (integralSubring la).subtype * f'.map (integralSubring la).subtype + v'.map (integralSubring la).subtype *
        derivative (f'.map (integralSubring la).subtype) - 1 = (u' * f' + v' * derivative f' - 1).map (integralSubring la).subtype := by
      simp [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, derivative_map]
    have hz : (u' * f' + v' * derivative f' - 1).map (integralResidueToSubfield la) = 0 := by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        ← derivative_map, hf'map, Polynomial.map_one, hUV, sub_self]
    have hc := congrArg (fun P => P.coeff i) hz
    simp only [coeff_map, coeff_zero] at hc
    rw [e, coeff_map]
    have h0 : integralResidue la ((u' * f' + v' * derivative f' - 1).coeff i) = 0 := by
      rw [← coe_integralResidueToSubfield, hc]; rfl
    rw [integralResidue_apply] at h0
    exact (residue_eq_zero_iff ((u' * f' + v' * derivative f' - 1).coeff i).2).1 h0
  · have e1 := (norm_eval_le_one_and_residue_eval la f' hz).2
    have e2 : (f'.map (integralResidue la)).eval (residue z) = φ.eval₂ (residueSubfield la).subtype (residue z) := by
      rw [← hf'map, eval₂_map, eval_map]; rfl
    rw [← e2, ← e1]
    exact (residue_eq_zero_iff (norm_eval_le_one_and_residue_eval la f' hz).1).symm

lemma norm_eval_lt_one (ι : A →+* Q) (g : A[X]) (hg : ∀ i, ‖ι (g.coeff i)‖ < 1) {z : Q} (hz : ‖z‖ ≤ 1) :
    ‖(g.map ι).eval z‖ < 1 := by
  rw [eval_eq_sum_range]
  refine norm_sum_lt_one _ _ fun i _ => ?_
  rw [coeff_map, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) (hg i)

lemma norm_eval_derivative_eq_one (ι : A →+* Q) (f₀ u₀ v₀ : A[X]) (hf : ∀ i, ‖ι (f₀.coeff i)‖ ≤ 1)
    (hu : ∀ i, ‖ι (u₀.coeff i)‖ ≤ 1) (hv : ∀ i, ‖ι (v₀.coeff i)‖ ≤ 1)
    (hΔ : ∀ i, ‖ι ((u₀ * f₀ + v₀ * derivative f₀ - 1).coeff i)‖ < 1) {z : Q} (hz : ‖z‖ ≤ 1)
    (h : ‖(f₀.map ι).eval z‖ < 1) : ‖(derivative (f₀.map ι)).eval z‖ = 1 := by
  have hE := norm_eval_lt_one ι _ hΔ hz
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one,
    eval_sub, eval_add, eval_mul, eval_one] at hE
  set U := (u₀.map ι).eval z
  set F := (f₀.map ι).eval z
  set V := (v₀.map ι).eval z
  set D := ((derivative f₀).map ι).eval z
  have hU : ‖U‖ ≤ 1 := norm_eval_le_one ι u₀ hu hz
  have hV : ‖V‖ ≤ 1 := norm_eval_le_one ι v₀ hv hz
  have hD : ‖D‖ ≤ 1 := norm_eval_le_one ι _ (norm_coeff_derivative_le_one ι f₀ hf) hz
  have hUF : ‖U * F‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hU) h
  have hVD : ‖V * D - 1‖ < 1 := by
    have e : V * D - 1 = (U * F + V * D - 1) - U * F := by ring
    rw [e, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hE (by rwa [norm_neg]))
  have hVD1 : ‖V * D‖ = 1 := norm_eq_one_of_norm_sub_lt_one (by simp) hVD
  rw [derivative_map]
  refine le_antisymm hD ?_
  by_contra hlt
  push Not at hlt
  rw [norm_mul] at hVD1
  have hlt2 : ‖V‖ * ‖D‖ < 1 := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hV) hlt
  linarith

end

end Desingularization.NilpotentDerivations.PrimitiveElements
