import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateAlgebraIntegerEvaluation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ} {P : Subfield H} {w : Fin m → H}

lemma evalInteger_sub (G G' : MvPolynomial (Fin m) (stalk P)) : evalIntegers P w (G - G') = evalIntegers P w G - evalIntegers P w G' :=
  MvPolynomial.eval₂_sub _ _ _

lemma evalInteger_mul (G G' : MvPolynomial (Fin m) (stalk P)) : evalIntegers P w (G * G') = evalIntegers P w G * evalIntegers P w G' :=
  MvPolynomial.eval₂_mul _ _

lemma evalInteger_pow (G : MvPolynomial (Fin m) (stalk P)) (n : ℕ) : evalIntegers P w (G ^ n) = evalIntegers P w G ^ n :=
  MvPolynomial.eval₂_pow _ _

lemma polynomial_sub_const {Pc : Subfield H} (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) :
    (P : Set H) ⊆ Pc := by
  rw [hPc]
  exact fun x hx => subset_closure ((le_sup_left : P ≤ Rationality P w) hx)

variable [CompleteSpace H]

theorem norm_lt (hG : GaussLemma P w) (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) {z c : H} (hz : z ∈ Pc) (hz1 : ‖z‖ = 1)
    (hc : c ∈ tateAlgebra P w) (hc1 : ‖c‖ = 1) (hcz : ∀ n : ℕ, c * z ^ n ∈ tateAlgebra P w) :
    ∃ G : MvPolynomial (Fin m) (stalk P), ‖z - evalIntegers P w G‖ < 1 := by
  have hz' : z ∈ closure (Rationality P w : Set H) := by rw [← hPc]; exact hz
  obtain ⟨r, hr, hzr⟩ := Metric.mem_closure_iff.1 hz' 1 zero_lt_one
  obtain ⟨a, ha, b, hb, rfl⟩ := rational_eq_div hr
  rw [dist_eq_norm] at hzr
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [div_zero, sub_zero, hz1] at hzr
    exact lt_irrefl _ hzr
  obtain ⟨π, hπP, hπ⟩ := hnorm ‖b‖ (norm_nonneg _)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hπ
    exact hb0 (norm_eq_zero.1 hπ.symm)
  set f := a / π with hfdef
  set g := b / π with hgdef
  have hg1 : ‖g‖ = 1 := by rw [hgdef, norm_div, hπ, div_self (norm_ne_zero_iff.2 hb0)]
  have hgf : ‖z * g - f‖ < 1 := by
    have e : z * g - f = g * (z - a / b) := by rw [hgdef, hfdef]; field_simp
    rw [e, norm_mul, hg1, one_mul]
    exact hzr
  have hf1 : ‖f‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (z * g) (f - z * g)
    rw [add_sub_cancel, norm_sub_rev, norm_mul, hz1, hg1, one_mul] at this
    exact this.trans (max_le le_rfl hgf.le)
  have hπinv : π⁻¹ ∈ powerSeries P w := C_mem_powerBounded (P.inv_mem hπP)
  have hfPW : f ∈ powerSeries P w := by
    rw [hfdef, div_eq_mul_inv]
    exact (powerSeries P w).mul_mem ha hπinv
  have hgPW : g ∈ powerSeries P w := by
    rw [hgdef, div_eq_mul_inv]
    exact (powerSeries P w).mul_mem hb hπinv
  obtain ⟨Gf, hGf⟩ := exists_evalInteger_of_mem_powerBounded hG hfPW hf1
  obtain ⟨Gg, hGg⟩ := exists_evalInteger_of_mem_powerBounded hG hgPW hg1.le
  obtain ⟨Gc, hGc⟩ := exists_evalInteger_of_mem_tateAlgebra hG hc hc1.le
  have hcz1 : ∀ n : ℕ, ‖c * z ^ n‖ = 1 := fun n => by rw [norm_mul, norm_pow, hz1, hc1]; simp
  choose Gq hGq using fun n : ℕ => exists_evalInteger_of_mem_tateAlgebra hG (hcz n) (hcz1 n).le
  have hzg1 : ‖z * g‖ ≤ 1 := by rw [norm_mul, hz1, hg1, one_mul]
  have hred : ∀ n : ℕ, reduction Gc * reduction Gf ^ n = reduction (Gq n) * reduction Gg ^ n := by
    intro n
    have hlt : ‖evalIntegers P w (Gc * Gf ^ n - Gq n * Gg ^ n)‖ < 1 := by
      have e : evalIntegers P w (Gc * Gf ^ n - Gq n * Gg ^ n) = (evalIntegers P w Gc - c) * f ^ n
          + c * (f ^ n - (z * g) ^ n) + (c * z ^ n - evalIntegers P w (Gq n)) * g ^ n := by
        simp only [evalInteger_sub, evalInteger_mul, evalInteger_pow, hGf, hGg]; ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
        · rw [norm_mul, norm_pow, norm_sub_rev]
          exact lt_of_le_of_lt
            (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hf1)) hGc
        · rw [norm_mul, hc1, one_mul]
          exact lt_of_le_of_lt (norm_pow_sub_pow_le hf1 hzg1 n) (by rw [norm_sub_rev]; exact hgf)
      · rw [norm_mul, norm_pow, hg1, one_pow, mul_one]
        exact hGq n
    have h2 := (evalInteger_lt_iff hG _).1 hlt
    simp only [reduction, map_sub, map_mul, map_pow] at h2
    exact sub_eq_zero.1 h2
  have hgne : reduction Gg ≠ 0 := fun h0 => by
    have := (evalInteger_lt_iff hG Gg).2 h0
    rw [hGg, hg1] at this
    exact lt_irrefl _ this
  have hcne : reduction Gc ≠ 0 := fun h0 => by
    have h1 := (evalInteger_lt_iff hG Gc).2 h0
    have h2 : ‖evalIntegers P w Gc‖ = ‖c‖ := norm_eq_of_norm_sub_lt (by rw [hc1]; exact hGc)
    rw [h2, hc1] at h1
    exact lt_irrefl _ h1
  have hdvd : reduction Gg ∣ reduction Gf := dvd_of_pow_dvd (reduction Gc) hcne _ (reduction Gg) (reduction Gf) le_rfl hgne
    fun n => ⟨reduction (Gq n), by rw [hred n, mul_comm]⟩
  obtain ⟨Qb, hQb⟩ := hdvd
  obtain ⟨GQ, hGQ⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Qb
  have hr0 : reduction (Gf - Gg * GQ) = 0 := by
    have e : reduction (Gf - Gg * GQ) = reduction Gf - reduction Gg * reduction GQ := by simp only [reduction, map_sub, map_mul]
    rw [e, show reduction GQ = Qb from hGQ, ← hQb, sub_self]
  have hlt2 := (evalInteger_lt_iff hG _).2 hr0
  rw [evalInteger_sub, evalInteger_mul, hGf, hGg] at hlt2
  refine ⟨GQ, ?_⟩
  calc ‖z - evalIntegers P w GQ‖ = ‖g * (z - evalIntegers P w GQ)‖ := by rw [norm_mul, hg1, one_mul]
    _ = ‖(z * g - f) + (f - g * evalIntegers P w GQ)‖ := by congr 1; ring
    _ < 1 := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hgf hlt2)

theorem norm_lt_scaled (hG : GaussLemma P w) (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) {Pc : Subfield H}
    (hPc : (Pc : Set H) = closure (Rationality P w : Set H)) {z c : H} (hz : z ∈ Pc) (hz0 : z ≠ 0)
    (hc : c ∈ tateAlgebra P w) (hc0 : c ≠ 0) (hcz : ∀ n : ℕ, c * z ^ n ∈ tateAlgebra P w) :
    ∃ A : MvPolynomial (Fin m) P, ‖z - MvPolynomial.eval₂ P.subtype w A‖ < ‖z‖ := by
  obtain ⟨π, hπP, hπ⟩ := hnorm ‖z‖ (norm_nonneg _)
  obtain ⟨σ, hσP, hσ⟩ := hnorm ‖c‖ (norm_nonneg _)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hπ
    exact hz0 (norm_eq_zero.1 hπ.symm)
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hσ
    exact hc0 (norm_eq_zero.1 hσ.symm)
  have hTT : ∀ x ∈ P, x ∈ tateAlgebra P w := fun x hx => powerBounded_le_tateAlgebra (C_mem_powerBounded hx)
  have hz' : z * π⁻¹ ∈ Pc := Pc.mul_mem hz (polynomial_sub_const hPc (P.inv_mem hπP))
  have hz1 : ‖z * π⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hπ, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0)]
  have hc' : c * σ⁻¹ ∈ tateAlgebra P w := (tateAlgebra P w).mul_mem hc (hTT _ (P.inv_mem hσP))
  have hc1 : ‖c * σ⁻¹‖ = 1 := by
    rw [norm_mul, norm_inv, hσ, mul_inv_cancel₀ (norm_ne_zero_iff.2 hc0)]
  have hcz' : ∀ n : ℕ, c * σ⁻¹ * (z * π⁻¹) ^ n ∈ tateAlgebra P w := by
    intro n
    have e : c * σ⁻¹ * (z * π⁻¹) ^ n = (c * z ^ n) * (σ⁻¹ * π⁻¹ ^ n) := by ring
    rw [e]
    exact (tateAlgebra P w).mul_mem (hcz n) ((tateAlgebra P w).mul_mem (hTT _ (P.inv_mem hσP))
      ((tateAlgebra P w).pow_mem (hTT _ (P.inv_mem hπP)) n))
  obtain ⟨G, hG'⟩ := norm_lt hG hnorm hPc hz' hz1 hc' hc1 hcz'
  refine ⟨MvPolynomial.C ⟨π, hπP⟩ * MvPolynomial.map (stalk P).subtype G, ?_⟩
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, ← evalInteger_eq]
  have e : z - (P.subtype ⟨π, hπP⟩) * evalIntegers P w G = π * (z * π⁻¹ - evalIntegers P w G) := by
    show z - π * evalIntegers P w G = _
    field_simp
  rw [e, norm_mul, hπ]
  exact mul_lt_of_lt_one_right (norm_pos_iff.2 hz0) hG'

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra
