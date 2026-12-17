import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinExtension
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem seriesCoeff_sum {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) {ι : Type*} (s : Finset ι) (f : ι → E) (e : ℕ) :
    seriesCoeff τ e (∑ i ∈ s, f i) = ∑ i ∈ s, seriesCoeff τ e (f i) := by
  simp only [seriesCoeff, map_sum]
  exact map_sum E.val _ _

theorem seriesCoeff_mul_of_eq_C {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) {x y : E} (hy : τ y = PowerSeries.C y) (e : ℕ) :
    seriesCoeff τ e (x * y) = seriesCoeff τ e x * y := by
  simp [seriesCoeff, map_mul, hy, PowerSeries.coeff_mul_C]

theorem norm_seriesCoeff_inv_mul_pow_lt {E : IntermediateField k Ω} (τ : E →ₐ[k] PowerSeries E) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    {t : ℝ} (ht : 0 ≤ t) {f : E} (hf0 : f ≠ 0)
    (hf : ∀ e, ‖seriesCoeff τ e f‖ * t ^ e ≤ ‖(f : Ω)‖) (hf' : ∀ e, 0 < e → ‖seriesCoeff τ e f‖ * t ^ e < ‖(f : Ω)‖) (e : ℕ) (he : 0 < e) :
    ‖seriesCoeff τ e f⁻¹‖ * t ^ e < ‖(f : Ω)‖⁻¹ := by
  have hfΩ : (f : Ω) ≠ 0 := by exact_mod_cast hf0
  have hpos : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hfΩ
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  have hrec := mul_seriesCoeff_inv_succ τ hτ0 hf0 n
  have key : ‖(f : Ω)‖ * (‖seriesCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1)) < 1 := by
    rw [← mul_assoc, ← norm_mul, hrec, norm_neg]
    refine norm_sum_mul_lt_of_forall_lt _ _ (pow_nonneg ht _) zero_lt_one fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [norm_mul, show n + 1 = (i + 1) + (n - i) by omega, pow_add]
    calc ‖seriesCoeff τ (i + 1) f‖ * ‖seriesCoeff τ (n - i) f⁻¹‖ * (t ^ (i + 1) * t ^ (n - i))
        = (‖seriesCoeff τ (i + 1) f‖ * t ^ (i + 1)) * (‖seriesCoeff τ (n - i) f⁻¹‖ * t ^ (n - i)) := by ring
      _ ≤ (‖seriesCoeff τ (i + 1) f‖ * t ^ (i + 1)) * ‖(f : Ω)‖⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_seriesCoeff_inv_mul_pow_le τ hτ0 ht hf0 hf _) (by positivity)
      _ < ‖(f : Ω)‖ * ‖(f : Ω)‖⁻¹ := mul_lt_mul_of_pos_right (hf' _ (Nat.succ_pos i)) (inv_pos.2 hpos)
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  calc ‖seriesCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1) = ‖(f : Ω)‖⁻¹ * (‖(f : Ω)‖ * (‖seriesCoeff τ (n + 1) f⁻¹‖ * t ^ (n + 1))) := by
        field_simp
    _ < ‖(f : Ω)‖⁻¹ * 1 := mul_lt_mul_of_pos_left key (inv_pos.2 hpos)
    _ = _ := mul_one _

section
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem evalAtAdjoined_eq_sum (p : MvPolynomial (Fin m) L) :
    evalAtAdjoined b p = ∑ d ∈ p.support, baseInclusion b (p.coeff d) * ∏ i, adjoinedElem b i ^ d i := by
  simp [evalAtAdjoined, MvPolynomial.eval₂_eq']

theorem extendedSeriesAlgHom_prod_pow (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (d : Fin m → ℕ) :
    extendedSeriesAlgHom A.τ hr hG A.τ0 (∏ i, adjoinedElem (L := L) b i ^ d i) = PowerSeries.C (∏ i, adjoinedElem (L := L) b i ^ d i) := by
  simp [map_prod, map_pow, extendedSeriesAlgHom_adjoinedElem]

theorem seriesCoeff_extendedSeriesAlgHom_evalAtAdjoined (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r) (p : MvPolynomial (Fin m) L) (e : ℕ) :
    seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e (evalAtAdjoined b p) = ∑ d ∈ p.support, seriesCoeff A.τ e (p.coeff d) * ∏ i, b i ^ d i := by
  rw [evalAtAdjoined_eq_sum, seriesCoeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [seriesCoeff_mul_of_eq_C _ (extendedSeriesAlgHom_prod_pow A hr hG _), seriesCoeff_extendedSeriesAlgHom_baseInclusion]
  simp

theorem norm_prod_pow_eq (hG : IsGaussTuple (normValuation Ω) L.val b r) (d : Fin m →₀ ℕ) :
    ‖∏ i, b i ^ d i‖ = ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by
  rw [norm_prod]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [norm_pow, ← hG.1 i]
  rfl

theorem norm_coeff_mul_le_norm_evalAtAdjoined (hG : IsGaussTuple (normValuation Ω) L.val b r) (p : MvPolynomial (Fin m) L) (d : Fin m →₀ ℕ) :
    ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) ≤ ‖((evalAtAdjoined b p : adjoinParams L b) : Ω)‖ := by
  have h := hG.2 p d
  rw [← coe_evalAtAdjoined] at h
  have := (NNReal.coe_le_coe.2 h)
  push_cast at this
  simpa [show ∀ x : Ω, ((normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ from fun x => rfl] using this

end

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
