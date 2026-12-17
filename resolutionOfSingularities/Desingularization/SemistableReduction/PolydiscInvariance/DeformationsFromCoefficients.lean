import Desingularization.SemistableReduction.PolydiscInvariance.RescalingUnitMultiples
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDeformationPreservesCoeffs
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem exists_mul_pow_mem_of_isIntegral {A : Subalgebra k K} (hA : SpansFractionField A) {x : K} (hx : IsIntegral A x) :
    ∃ d ∈ A, d ≠ 0 ∧ ∀ n : ℕ, d * x ^ n ∈ A := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  set m := p.natDegree
  have hf := fun i : ℕ => hA (x ^ i)
  choose a ha b hb hb0 hxab using hf
  refine ⟨∏ i ∈ Finset.range (m + 1), b i, Subalgebra.prod_mem _ (fun i _ => hb i),
    Finset.prod_ne_zero_iff.2 (fun i _ => hb0 i), ?_⟩
  have hlow : ∀ i ∈ Finset.range (m + 1), (∏ j ∈ Finset.range (m + 1), b j) * x ^ i ∈ A := by
    intro i hi
    rw [← Finset.mul_prod_erase _ _ hi, mul_comm (b i), mul_assoc, hxab i, mul_div_cancel₀ _ (hb0 i)]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun j _ => hb j)) (ha i)
  intro n
  set q := (Polynomial.X ^ n : Polynomial A) %ₘ p
  have hq : Polynomial.aeval x q = x ^ n := by
    have h := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial A) p
    have h2 := congrArg (Polynomial.aeval x) h
    have hp' : Polynomial.aeval x p = 0 := by rw [Polynomial.aeval_def]; exact hp
    rw [map_add, map_mul, hp', zero_mul, add_zero] at h2
    simpa using h2
  have hdeg : q.natDegree < m + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hpm)
  rw [← hq, Polynomial.aeval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun i hi => ?_)
  rw [Algebra.smul_def, mul_left_comm]
  exact Subalgebra.mul_mem _ (by simp) (hlow i hi)

noncomputable def constantCoeffAlgHom : MvPowerSeries σ K' →ₐ[k] K' :=
  { (constantCoeff : MvPowerSeries σ K' →+* K') with
    commutes' := fun c => by simp [MvPowerSeries.algebraMap_apply] }

theorem constantCoeffAlgHom_apply (F : MvPowerSeries σ K') : (constantCoeffAlgHom (k := k) F) = constantCoeff F := rfl

theorem isDeformation_of_coeff_eq (hB : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {s : ℕ} {v : Fin s → K'} {τ : SeriesAlgHom k K σ} {τ' : SeriesAlgHom k K' σ}
    {h : K} {g : K'} (hV : IsPureTranscendentalExtension i v) (hτ : IsDeformation τ)
    (hcoef : ∀ f d, coeff d (τ' (i f)) = g ^ Finsupp.degree d * i (h ^ Finsupp.degree d * coeff d (τ f)))
    (hv : ∀ b, MapsToUnitMultiple ((⊥ : Subalgebra k K') : Set K') τ' (v b)) : IsDeformation τ' := by
  have e := hB.hom_ext (Set.range i ∪ Set.range v) ((constantCoeffAlgHom (k := k) (σ := σ)).comp τ') (AlgHom.id k K') hV.2 ?_
  · intro f
    have := congrArg (fun φ : K' →ₐ[k] K' => φ f) e
    simpa [constantCoeffAlgHom_apply] using this
  · rintro f (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · show constantCoeff (τ' (i a)) = i a
      rw [← coeff_zero_eq_constantCoeff_apply, hcoef]
      simp [hτ a]
    · obtain ⟨u, -, hu1, e⟩ := hv b
      show constantCoeff (τ' (v b)) = v b
      rw [e, map_mul, constantCoeff_C, hu1, mul_one]

end Desingularization.SemistableReduction.CubeTranslations.ScaledDeformationPreservesCoeffs
