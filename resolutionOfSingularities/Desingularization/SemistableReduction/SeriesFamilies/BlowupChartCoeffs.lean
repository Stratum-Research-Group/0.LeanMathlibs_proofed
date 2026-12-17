import Desingularization.SemistableReduction.SeriesFamilies.CoeffPreservationNormalization
import Desingularization.SemistableReduction.SeriesFamilies.NonUnitCoeffs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.NormalizationPreservesCoeffs
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem preservesCoeffs_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) (hN : NormalizationFinite k) (hIc : IntegralClosureProperties k) (hA : CoeffSpanProperties k) [Finite σ] (τ : SeriesAlgHom k K σ)
    {A : Subalgebra k K} {S : Set K} {s : K} (hτ : IsDeformation τ) (hch : Desingularization.LogRegularModels.IsAffineChart A) (hkA : PreservesCoeffs τ A)
    (hS : S.Finite) (_hSA : S ⊆ A) (hs : s ∈ S) (hs0 : s ≠ 0)
    (hic : ∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ f ∈ S, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (Desingularization.LogRegularModels.spanIn R S)) (τ f)) :
    PreservesCoeffs τ (normalizedBlowupChart A S s) ∧ MapsToUnitMultiple (normalizedBlowupChart A S s) τ s := by
  classical
  set B := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S) with hBdef
  have hblc : normalizedBlowupChart A S s = Desingularization.LogRegularModels.normalization B := rfl
  have hAB : A ≤ B := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hBN : B ≤ Desingularization.LogRegularModels.normalization B := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))
  have key : ∀ f ∈ S, ∀ d, coeff d (τ f) / s ∈ normalizedBlowupChart A S s := by
    intro f hf d
    rw [hblc]
    refine Algebra.subset_adjoin (show IsIntegral B (coeff d (τ f) / s) from ?_)
    rw [hB.normal_val]
    intro O hO hBO
    obtain ⟨hOloc, -, -⟩ := hB.val hO
    obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre hOloc (hAB.trans hBO)
    have h1 := (hIc.val.1 (hic R hR f hf d)) O hO hdom.1
    have hSO : ∀ t ∈ S, t / s ∈ O := fun t ht => hBO (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
    exact div_mem_of_mem_spanIn le_rfl (div_mem_of_mem_spanIn hdom.1 hSO) _ h1
  set u : MvPowerSeries σ K := C s⁻¹ * τ s with hu
  have huc : HasCoeffsIn (normalizedBlowupChart A S s : Set K) u := fun d => by
    rw [hu, coeff_C_mul, inv_mul_eq_div]; exact key s hs d
  have hu1 : constantCoeff u = 1 := by
    rw [hu, map_mul, constantCoeff_C, hτ s, inv_mul_cancel₀ hs0]
  have hus : τ s = C s * u := by
    rw [hu, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs0, map_one, one_mul]
  have hU1 : Desingularization.LogRegularModels.IsUnitIn (normalizedBlowupChart A S s) (constantCoeff u) := by
    rw [hu1]; exact ⟨(normalizedBlowupChart A S s).one_mem, one_ne_zero, by rw [inv_one]; exact (normalizedBlowupChart A S s).one_mem⟩
  obtain ⟨huinv, huu⟩ := hA.coefIn_inv huc hU1
  have hdiv : ∀ f ∈ S, HasCoeffsIn (normalizedBlowupChart A S s : Set K) (τ (f / s)) := by
    intro f hf
    have hV : HasCoeffsIn (normalizedBlowupChart A S s : Set K) (C s⁻¹ * τ f) := fun d => by
      rw [coeff_C_mul, inv_mul_eq_div]; exact key f hf d
    have h1 : τ (f / s) * u = C s⁻¹ * τ f := by
      have : τ f = τ (f / s) * τ s := by rw [← map_mul, div_mul_cancel₀ _ hs0]
      rw [this, hus, hu]
      rw [show C s⁻¹ * (τ (f / s) * (C s * (C s⁻¹ * τ s))) = τ (f / s) * (C s⁻¹ * τ s) * (C (s⁻¹ * s)) by
        rw [map_mul]; ring]
      rw [inv_mul_cancel₀ hs0, map_one, mul_one]
    have h2 : τ (f / s) = C s⁻¹ * τ f * u⁻¹ := by
      rw [← h1, mul_assoc, huu, mul_one]
    rw [h2]; exact hasCoeffsIn_mul (O := (normalizedBlowupChart A S s).toSubring) hV huinv
  have hgen : ∀ f ∈ B, HasCoeffsIn (Desingularization.LogRegularModels.normalization B : Set K) (τ f) := by
    refine hasCoeffsIn_of_mem_adjoin τ (Desingularization.LogRegularModels.normalization B) ?_
    rintro f (hf | ⟨t, ht, rfl⟩)
    · exact fun d => hBN (hAB (hkA f hf d))
    · exact hdiv t ht
  have hBfg : B.FG := by
    rw [hBdef, Algebra.adjoin_union, Algebra.adjoin_eq]
    refine Subalgebra.FG.sup hch.1 ⟨(hS.image (fun f => f / s)).toFinset, by simp⟩
  have hBfrac : SpansFractionField B := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hch.2.1 x
    exact ⟨a, hAB ha, b, hAB hb, hb0, rfl⟩
  refine ⟨?_, u, huc, hu1, hus⟩
  rw [hblc]
  exact preservesCoeffs_normalize hB hN τ hτ hBfg hBfrac hgen

end
end Desingularization.SemistableReduction.BallFamilies.NormalizationPreservesCoeffs
