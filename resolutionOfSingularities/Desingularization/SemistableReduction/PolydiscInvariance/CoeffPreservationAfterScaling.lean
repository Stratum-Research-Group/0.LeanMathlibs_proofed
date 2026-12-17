import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ScaledDenominatorBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization Desingularization.SemistableReduction.CubeTranslations.DenominatorBounds
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem preservesCoeffsAfterScaling_of_coeffSpanProperties (hA : CoeffSpanProperties k) : PreservesCoeffsAfterScaling k := by
  classical
  intro K _ _ σ τ R B R₁ p j N T hmove hkeepR hpR hjR hj0 hpj hTfin hT hB hloc
  choose! n hn using hT
  refine ⟨N + N * ∑ g ∈ hTfin.toFinset, n g, fun M hM => ?_⟩
  have hBR : (R : Set K) ⊆ B := by rw [hB]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBT : T ⊆ B := by rw [hB]; exact fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have hRR : R ≤ R₁ := fun x hx => hloc.1 (hBR hx)
  have hc0 : ∀ f, constantCoeff (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) f) = f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaleAlgHom_pow, map_zero, mul_zero, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hmove f]
  have hOneMulLe : 1 * N ≤ M := by omega
  have hV1 : HasCoeffsIn (R₁ : Set K) (C (j ^ 1)⁻¹ * Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) j) :=
    hasCoeffsIn_C_inv_pow_mul_scaled hRR τ hmove hkeepR hpR hpj hjR (by rw [pow_one, div_self hj0]; exact R₁.one_mem) hOneMulLe
  have hV01 : constantCoeff (C (j ^ 1)⁻¹ * Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) j) = 1 := by
    rw [map_mul, constantCoeff_C, hc0, pow_one, inv_mul_cancel₀ hj0]
  have hsj1 : Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) j = C j * (C (j ^ 1)⁻¹ * Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) j) := by
    rw [← mul_assoc, ← map_mul, pow_one, mul_inv_cancel₀ hj0, map_one, one_mul]
  obtain ⟨V, hV, hV0, hsj⟩ : ∃ V : MvPowerSeries σ K, HasCoeffsIn (R₁ : Set K) V ∧ constantCoeff V = 1 ∧
      Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) j = C j * V := ⟨_, hV1, hV01, hsj1⟩
  clear hV1 hV01 hsj1
  have hVn : ∀ m : ℕ, HasCoeffsIn (R₁ : Set K) (V ^ m)⁻¹ ∧
      V ^ m * (V ^ m)⁻¹ = 1 :=
    fun m => hA.coefIn_inv (mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn R₁ σ).pow_mem (mem_seriesWithCoeffsIn.mpr hV) m))
      (by rw [map_pow, hV0, one_pow]; exact isUnitIn_one R₁)
  have hle : Algebra.adjoin k ((R : Set K) ∪ T) ≤ (seriesWithCoeffsIn R₁ σ).comap (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M)) := by
    rw [Algebra.adjoin_le_iff]
    rintro g (hg | hg)
    · show HasCoeffsIn (R₁ : Set K) (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) g)
      intro d; rw [coeff_rescaleAlgHom_pow]; exact hRR (R.mul_mem (R.pow_mem hpR _) (hkeepR g hg d))
    · show HasCoeffsIn (R₁ : Set K) (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) g)
      have hm : n g * N ≤ M := by
        have h1 : n g ≤ ∑ g ∈ hTfin.toFinset, n g :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hTfin.mem_toFinset.mpr hg)
        have h2 := Nat.mul_le_mul_left N h1
        rw [mul_comm] at h2; omega
      have hjm : j ^ n g ≠ 0 := pow_ne_zero _ hj0
      have hW := hasCoeffsIn_C_inv_pow_mul_scaled hRR τ hmove hkeepR hpR hpj (hn g hg)
        (by rw [mul_div_cancel_left₀ g hjm]; exact hloc.1 (hBT hg)) hm
      have hC : C (j ^ n g)⁻¹ * C (j ^ n g) = (1 : MvPowerSeries σ K) := by
        rw [← map_mul, inv_mul_cancel₀ hjm, map_one]
      have key : Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) g = C (j ^ n g)⁻¹ * Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) (j ^ n g * g) *
          (V ^ n g)⁻¹ := by
        rw [map_mul, map_pow, hsj, mul_pow, ← map_pow]
        calc Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) g
            = C (j ^ n g)⁻¹ * C (j ^ n g) * (V ^ n g *
              (V ^ n g)⁻¹) * Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) g := by
              rw [hC, (hVn (n g)).2]; ring
          _ = _ := by ring
      rw [key]
      exact mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn R₁ σ).mul_mem (mem_seriesWithCoeffsIn.mpr hW) (mem_seriesWithCoeffsIn.mpr (hVn (n g)).1))
  have hBφ : ∀ f ∈ B, HasCoeffsIn (R₁ : Set K) (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) f) := fun f hf =>
    hle (by rw [← hB]; exact hf)
  intro f hf d
  rw [← Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom_apply]
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 f hf
  have hb0 : b ≠ 0 := hbU.2.1
  have hinv := hA.coefIn_inv (hBφ b hb) (by rw [hc0]; exact hbU)
  have key : Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) (a / b) =
      Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) a * (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) b)⁻¹ := by
    calc Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) (a / b)
        = Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) (a / b) * (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) b * (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) b)⁻¹) := by
          rw [hinv.2, mul_one]
      _ = Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) (a / b * b) * (Desingularization.SemistableReduction.CubeTranslations.VisibilityDescendsToSpecialization.rescaleAlgHom τ (fun _ => p ^ M) b)⁻¹ := by rw [map_mul]; ring
      _ = _ := by rw [div_mul_cancel₀ a hb0]
  rw [key]
  exact mem_seriesWithCoeffsIn.mp ((seriesWithCoeffsIn R₁ σ).mul_mem (mem_seriesWithCoeffsIn.mpr (hBφ a ha)) (mem_seriesWithCoeffsIn.mpr hinv.1)) d

end Desingularization.SemistableReduction.CubeTranslations
