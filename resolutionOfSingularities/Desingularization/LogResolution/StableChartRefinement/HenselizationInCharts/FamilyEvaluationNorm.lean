import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PBasisSpanning
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem expansionCoeff_sum {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) {ι : Type*} (s : Finset ι) (f : ι → E) (e : ℕ) :
    expansionCoeff τ e (∑ i ∈ s, f i) = ∑ i ∈ s, expansionCoeff τ e (f i) := by
  simp only [expansionCoeff, map_sum]; exact map_sum E.val _ _

theorem expansionCoeff_mul_of_eq_C {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) {x y : E} (hy : τ y = PowerSeries.C y) (e : ℕ) :
    expansionCoeff τ e (x * y) = expansionCoeff τ e x * y := by
  simp [expansionCoeff, map_mul, hy, PowerSeries.coeff_mul_C]

theorem norm_expansionCoeff_inv_mul_pow_lt {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    {t : ℝ} (ht : 0 ≤ t) {f : E} (hf0 : f ≠ 0)
    (hf : ∀ e, ‖expansionCoeff τ e f‖ * t ^ e ≤ ‖(f : Ω)‖) (hf' : ∀ e, 0 < e → ‖expansionCoeff τ e f‖ * t ^ e < ‖(f : Ω)‖) (e : ℕ) (he : 0 < e) :
    ‖expansionCoeff τ e f⁻¹‖ * t ^ e < ‖(f : Ω)‖⁻¹ := by
  have hfΩ : (f : Ω) ≠ 0 := by exact_mod_cast hf0
  have hpos : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hfΩ
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have hrec := mul_expansionCoeff_inv_succ τ hτ0 hf0 n
  have key : ‖(f : Ω)‖ * (‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1)) < 1 := by
    rw [← mul_assoc, ← norm_mul, hrec, norm_neg]
    refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg ht _) zero_lt_one fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, show n + 1 = (i + 1) + (n - i) by omega, pow_add]
    calc ‖expansionCoeff τ (i + 1) f‖ * ‖expansionCoeff τ (n - i) f⁻¹‖ * (t ^ (i + 1) * t ^ (n - i))
        = (‖expansionCoeff τ (i + 1) f‖ * t ^ (i + 1)) * (‖expansionCoeff τ (n - i) f⁻¹‖ * t ^ (n - i)) := by ring
      _ ≤ (‖expansionCoeff τ (i + 1) f‖ * t ^ (i + 1)) * ‖(f : Ω)‖⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_expansionCoeff_inv_mul_pow_le τ hτ0 ht hf0 hf _) (by positivity)
      _ < ‖(f : Ω)‖ * ‖(f : Ω)‖⁻¹ := mul_lt_mul_of_pos_right (hf' _ (Nat.succ_pos i)) (inv_pos.2 hpos)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  calc ‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1) = ‖(f : Ω)‖⁻¹ * (‖(f : Ω)‖ * (‖expansionCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1))) := by
        field_simp
    _ < ‖(f : Ω)‖⁻¹ * 1 := mul_lt_mul_of_pos_left key (inv_pos.2 hpos)
    _ = _ := mul_one _

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem evalFamily_eq_sum (p : MvPolynomial (Fin m) L) :
    evalFamily b p = ∑ d ∈ p.support, inclusion b (p.coeff d) * ∏ i, familyElem b i ^ d i := by
  simp [evalFamily, MvPolynomial.eval₂_eq']

theorem extendedTaylorAlgHom_prod_pow (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (d : Fin m → ℕ) :
    extendedTaylorAlgHom A.τ hr hG A.τ0 (∏ i, familyElem (L := L) b i ^ d i) = PowerSeries.C (∏ i, familyElem (L := L) b i ^ d i) := by
  simp [map_prod, map_pow, extendedTaylorAlgHom_familyElem]

theorem expansionCoeff_extendedTaylorAlgHom_evalFamily (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r) (p : MvPolynomial (Fin m) L) (e : ℕ) :
    expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (evalFamily b p) = ∑ d ∈ p.support, expansionCoeff A.τ e (p.coeff d) * ∏ i, b i ^ d i := by
  rw [evalFamily_eq_sum, expansionCoeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [expansionCoeff_mul_of_eq_C _ (extendedTaylorAlgHom_prod_pow A hr hG _), expansionCoeff_extendedTaylorAlgHom_inclusion]
  simp

theorem norm_prod_pow_eq_prod_radius_pow (hG : IsGaussPoint (normValuation Ω) L.val b r) (d : Fin m →₀ ℕ) :
    ‖∏ i, b i ^ d i‖ = ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by
  rw [norm_prod]; push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_pow, ← hG.1 i]; rfl

theorem norm_coeff_mul_le_norm_evalFamily (hG : IsGaussPoint (normValuation Ω) L.val b r) (p : MvPolynomial (Fin m) L) (d : Fin m →₀ ℕ) :
    ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) ≤ ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := by
  have h := hG.2 p d
  rw [← coe_evalFamily] at h
  have := (NNReal.coe_le_coe.2 h)
  push_cast at this
  simpa [show ∀ x : Ω, ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ from fun x => rfl] using this

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
