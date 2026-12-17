import Desingularization.WeightedSupNorm.GaussField

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open TensorProduct

variable {κ M : Type u} [Field κ] [NormedField M] [IsUltrametricDist M] [Algebra κ M]

section
variable {A : Type u} [Field A] [Algebra κ A] [IsDomain (M ⊗[κ] A)] (hR : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.IsTrivialNormWithResidueField κ M)

theorem tensorEmbedding_injective : Function.Injective (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField (A := A) hR) := by
  intro x y h
  have := congrArg (WithAbs.equiv (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussAbsoluteValue A hR)) h
  exact IsFractionRing.injective (M ⊗[κ] A) (FractionRing (M ⊗[κ] A)) this

theorem exists_mul_tensorEmbedding_eq_tensorEmbedding (y : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR) : ∃ n d : M ⊗[κ] A, d ≠ 0 ∧ y * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR n := by
  obtain ⟨n, d, hd, h⟩ := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.exists_mul_algebraMap_eq_algebraMap (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_mul (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A) hR.triv hR.res) (fun _ => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_eq_zero _) y.ofAbs
  refine ⟨n, d, hd, ?_⟩
  apply WithAbs.ofAbs_injective
  exact h

theorem exists_norm_sub_rightEmbedding_lt_one (y : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.GaussField A hR) (hy : ‖y‖ ≤ 1) : ∃ r : A, ‖y - Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR r‖ < 1 := by
  obtain ⟨n, d, hd, hyd⟩ := exists_mul_tensorEmbedding_eq_tensorEmbedding hR y
  have hjd : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d ≠ 0 := fun h => hd (tensorEmbedding_injective hR (by rw [h, map_zero]))
  by_cases hn : n = 0
  · refine ⟨0, ?_⟩
    have : y = 0 := by
      rw [hn, map_zero] at hyd; exact (mul_eq_zero.mp hyd).resolve_right hjd
    simp [this]
  set b := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.vectorSpaceBasis κ A
  obtain ⟨l, a, w, hl, ha, hw, hn'⟩ := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.exists_eq_smul_one_tmul_add_of_ne_zero b hR.triv hR.res n hn
  obtain ⟨l', a', w', hl', ha', hw', hd'⟩ := Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.exists_eq_smul_one_tmul_add_of_ne_zero b hR.triv hR.res d hd
  have hl'0 : l' ≠ 0 := by
    intro h; rw [h, nnnorm_zero] at hl'; exact hd ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_eq_zero b).mp hl'.symm)
  have hnorm : ‖y‖ = ‖l‖ / ‖l'‖ := by
    have h1 : ‖y‖ * ‖Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d‖ = ‖Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR n‖ := by rw [← norm_mul, hyd]
    rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_tensorToGaussField, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_tensorToGaussField, ← hl, ← hl'] at h1
    have : (0 : ℝ) < ‖l'‖ := norm_pos_iff.mpr hl'0
    rw [eq_div_iff this.ne']; exact_mod_cast h1
  set q := l / l'
  have hq : ‖q‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, norm_div, ← hnorm]; exact hy
  obtain ⟨c, hc⟩ := hR.res q hq
  refine ⟨algebraMap κ A c * (a / a'), ?_⟩
  set r := algebraMap κ A c * (a / a')
  let am := algebraMap M (M ⊗[κ] A)
  have hsm : ∀ (m : M) (z : M ⊗[κ] A), m • z = am m * z := fun m z => Algebra.smul_def m z
  have hsm' : ∀ m : M, m ⊗ₜ[κ] a = am m * (1 : M) ⊗ₜ[κ] a := fun m => by
    rw [← hsm, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hra : (1 : M) ⊗ₜ[κ] r * (1 : M) ⊗ₜ[κ] a' = am (algebraMap κ M c) * (1 : M) ⊗ₜ[κ] a := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have : r * a' = algebraMap κ A c * a := by
      simp only [r]; field_simp
    rw [this, ← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      ← Algebra.algebraMap_eq_smul_one, hsm']
  set z := (q - algebraMap κ M c) • ((1 : M) ⊗ₜ[κ] a) + q • w - (1 : M) ⊗ₜ[κ] r * w'
  have hz : n - (1 : M) ⊗ₜ[κ] r * d = l' • z := by
    rw [hn', hd']
    have hlq : l = l' * q := by simp only [q]; field_simp
    simp only [z, hsm, hlq, map_mul, map_sub]
    linear_combination (-(am l')) * hra
  have hzlt : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b z < 1 := by
    have h1 : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b ((q - algebraMap κ M c) • ((1 : M) ⊗ₜ[κ] a)) < 1 := by
      rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_smul, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_one_tmul_of_ne_zero b hR.triv ha, mul_one]; exact hc
    have h2 : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b (q • w) < 1 := by
      rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_smul]
      exact (mul_le_of_le_one_left zero_le hq).trans_lt hw
    have h3 : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b ((1 : M) ⊗ₜ[κ] r * w') < 1 :=
      (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_mul_le b hR.triv _ _).trans_lt (by
        calc Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b ((1 : M) ⊗ₜ[κ] r) * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b w' ≤ 1 * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b w' :=
              mul_le_mul_of_nonneg_right (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_one_tmul_le b hR.triv r) zero_le
          _ < 1 := by rw [one_mul]; exact hw')
    exact (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_sub_le_max b _ _).trans_lt (max_lt ((Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_add_le_max b _ _).trans_lt (max_lt h1 h2)) h3)
  have hy' : y - Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.rightToGaussField hR r = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR (n - (1 : M) ⊗ₜ[κ] r * d) / Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField hR d := by
    rw [eq_div_iff hjd, sub_mul, hyd, map_sub, map_mul (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.tensorToGaussField (A := A) hR) ((1 : M) ⊗ₜ[κ] r) d]; rfl
  rw [hy', norm_div, hz, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_tensorToGaussField, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.norm_tensorToGaussField, Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_smul, hd', Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_smul,
    Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm_one_tmul_add_of_lt_one b hR.triv ha' hw', mul_one]
  have hpos : (0 : ℝ) < ‖l'‖₊ := by rw [coe_nnnorm]; exact norm_pos_iff.mpr hl'0
  have e : ((‖l'‖₊ * Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b z : NNReal) : ℝ) / ‖l'‖₊ = Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.gaussNorm b z := by
    rw [NNReal.coe_mul]; field_simp
  rw [e]
  exact_mod_cast hzlt
end

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
