import Desingularization.SemistableReduction.SeriesFamilies.MonomialTimesUnit
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PairScaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem exists_ratiosAlgIndependentAt_of_leadingCoeffsAlgIndep (hG : BallFamilies.GaussNormProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {z ξ : Subalgebra k K} (hN : IsNoetherianRing z)
    {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hwz : w.HasCenter z) (hηξ : η.HasCenter ξ) (hzξ : IsLocalizationOf z ξ)
    [Finite σ] (τ : SeriesAlgHom k K σ) (hkeep : PreservesCoeffs τ z) (hηv : ∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ f))
    (hmono : ∀ n ∈ Desingularization.LogRegularModels.monomials π ξ, ∃ m ∈ Desingularization.LogRegularModels.monomials π z, Desingularization.LogRegularModels.IsUnitIn ξ (n / m)) (hsc : ∀ m ∈ Desingularization.LogRegularModels.monomials π z, MapsToUnitMultiple z τ m)
    {ρ : ℕ} (n d a b : Fin ρ → K)
    (hcond : ∀ i, n i ∈ z ∧ d i ∈ z ∧ n i ∈ Desingularization.LogRegularModels.monomials π ξ ∧ d i ∈ Desingularization.LogRegularModels.monomials π ξ ∧ Desingularization.LogRegularModels.IsUnitIn w.R (a i) ∧ Desingularization.LogRegularModels.IsUnitIn w.R (b i) ∧
      w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i))
    (hind : LeadingCoeffsAlgIndep w (fun i => C (a i)⁻¹ * τ (n i)) (fun i => C (b i)⁻¹ * τ (d i))) :
    ∃ (N U N' U' : Fin ρ → K), (∀ i, N i ∈ Desingularization.LogRegularModels.monomials π z ∧ N' i ∈ Desingularization.LogRegularModels.monomials π z ∧ U i ∈ z ∧ U' i ∈ z ∧
      HasUnitCoeff z (τ (U i)) ∧ HasUnitCoeff z (τ (U' i))) ∧
      RatiosAlgIndependentAt z (fun i => C (N i)⁻¹ * τ (N i * U i)) (fun i => C (N' i)⁻¹ * τ (N' i * U' i)) := by
  choose m u1 u2 hm hu1 hu2 hu1ξ hu2ξ hne using fun i => exists_mul_unit_eq_monomial_mul_unit hzξ hmono (hcond i).2.2.1
  choose m' u3 u4 hm' hu3 hu4 hu3ξ hu4ξ hde using fun i => exists_mul_unit_eq_monomial_mul_unit hzξ hmono (hcond i).2.2.2.1
  have hzw : z ≤ w.R := hwz.1
  have hξη : ξ ≤ η.R := hηξ.1
  have hzη : z ≤ η.R := hzξ.1.trans hξη
  have hSN := hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hwz
  obtain ⟨h, hh⟩ : ∃ h : Fin ρ → K, ∀ i, h i = u2 i * u4 i := ⟨_, fun _ => rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin ρ → K, ∀ i, U i = u1 i * u4 i := ⟨_, fun _ => rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Fin ρ → K, ∀ i, U' i = u3 i * u2 i := ⟨_, fun _ => rfl⟩
  have hhz : ∀ i, h i ∈ z := fun i => by rw [hh]; exact z.mul_mem (hu2 i) (hu4 i)
  have hUz : ∀ i, U i ∈ z := fun i => by rw [hU]; exact z.mul_mem (hu1 i) (hu4 i)
  have hU'z : ∀ i, U' i ∈ z := fun i => by rw [hU']; exact z.mul_mem (hu3 i) (hu2 i)
  have hhξ : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (h i) := fun i => by rw [hh]; exact isUnitIn_mul (hu2ξ i) (hu4ξ i)
  have hUξ : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (U i) := fun i => by rw [hU]; exact isUnitIn_mul (hu1ξ i) (hu4ξ i)
  have hU'ξ : ∀ i, Desingularization.LogRegularModels.IsUnitIn ξ (U' i) := fun i => by rw [hU']; exact isUnitIn_mul (hu3ξ i) (hu2ξ i)
  have key1 : ∀ i, n i * h i = m i * U i := fun i => by
    rw [hh, hU]; linear_combination u4 i * hne i
  have key2 : ∀ i, d i * h i = m' i * U' i := fun i => by
    rw [hh, hU']; linear_combination u2 i * hde i
  have hmz : ∀ i, m i ∈ z := fun i => (hm i).1
  have hm'z : ∀ i, m' i ∈ z := fun i => (hm' i).1
  have hm0 : ∀ i, m i ≠ 0 := fun i => (hm i).2.1
  have hm'0 : ∀ i, m' i ≠ 0 := fun i => (hm' i).2.1
  have ha0 : ∀ i, a i ≠ 0 := fun i => (hcond i).2.2.2.2.1.2.1
  have hb0 : ∀ i, b i ≠ 0 := fun i => (hcond i).2.2.2.2.2.1.2.1
  choose s hs hs0 hτm using fun i => hsc (m i) (hm i)
  choose s' hs' hs'0 hτm' using fun i => hsc (m' i) (hm' i)
  have gτ : ∀ x ∈ z, Desingularization.LogRegularModels.IsUnitIn ξ x → Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ x) = 1 := fun x hx hxu => by
    rw [← hηv x hx]; exact value_eq_one_of_isUnitIn hηξ hxu
  have hvm : ∀ i, η.v (m i) = w.v (m i) := fun i => by
    rw [hηv _ (hmz i)]; exact hG.scales hSN (hmz i) (hsc _ (hm i))
  have hvm' : ∀ i, η.v (m' i) = w.v (m' i) := fun i => by
    rw [hηv _ (hm'z i)]; exact hG.scales hSN (hm'z i) (hsc _ (hm' i))
  have hva : ∀ i, w.v (a i) = w.v (m i) := fun i => by
    have e1 := η.mul _ (hzη (hcond i).1) _ (hzη (hhz i))
    have e2 := η.mul _ (hzη (hmz i)) _ (hzη (hUz i))
    rw [key1, e2, value_eq_one_of_isUnitIn hηξ (hhξ i), value_eq_one_of_isUnitIn hηξ (hUξ i), mul_one, mul_one] at e1
    rw [(hcond i).2.2.2.2.2.2.1, ← e1, hvm]
  have hvb : ∀ i, w.v (b i) = w.v (m' i) := fun i => by
    have e1 := η.mul _ (hzη (hcond i).2.1) _ (hzη (hhz i))
    have e2 := η.mul _ (hzη (hm'z i)) _ (hzη (hU'z i))
    rw [key2, e2, value_eq_one_of_isUnitIn hηξ (hhξ i), value_eq_one_of_isUnitIn hηξ (hU'ξ i), mul_one, mul_one] at e1
    rw [(hcond i).2.2.2.2.2.2.2, ← e1, hvm']
  have hmU : ∀ i, Desingularization.LogRegularModels.IsUnitIn w.R (m i) := fun i =>
    isUnitIn_of_value_ne_zero (hzw (hmz i)) (by rw [← hva]; exact value_ne_zero_of_isUnitIn (hcond i).2.2.2.2.1)
  have hm'U : ∀ i, Desingularization.LogRegularModels.IsUnitIn w.R (m' i) := fun i =>
    isUnitIn_of_value_ne_zero (hzw (hm'z i)) (by rw [← hvb]; exact value_ne_zero_of_isUnitIn (hcond i).2.2.2.2.2.1)
  obtain ⟨E, hE⟩ : ∃ E : Fin ρ → MvPowerSeries σ K, ∀ i, E i = C (m i)⁻¹ * τ (n i) := ⟨_, fun _ => rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Fin ρ → MvPowerSeries σ K, ∀ i, E' i = C (m' i)⁻¹ * τ (d i) :=
    ⟨_, fun _ => rfl⟩
  have hF' : (fun i => C (m i)⁻¹ * τ (m i * U i)) = fun i => τ (h i) * E i := funext fun i => by
    rw [← key1, map_mul, hE]; ring
  have hG' : (fun i => C (m' i)⁻¹ * τ (m' i * U' i)) = fun i => τ (h i) * E' i := funext fun i => by
    rw [← key2, map_mul, hE']; ring
  have hF's : ∀ i, C (m i)⁻¹ * τ (m i * U i) = s i * τ (U i) := fun i => by
    rw [map_mul, hτm i, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm0 i), map_one, one_mul]
  have hG's : ∀ i, C (m' i)⁻¹ * τ (m' i * U' i) = s' i * τ (U' i) := fun i => by
    rw [map_mul, hτm' i, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm'0 i), map_one, one_mul]
  have cF' : ∀ i, HasCoeffsIn (z : Set K) (C (m i)⁻¹ * τ (m i * U i)) := fun i => by
    rw [hF's]; exact hasCoeffsIn_mul (hs i) (hkeep _ (hUz i))
  have cG' : ∀ i, HasCoeffsIn (z : Set K) (C (m' i)⁻¹ * τ (m' i * U' i)) := fun i => by
    rw [hG's]; exact hasCoeffsIn_mul (hs' i) (hkeep _ (hU'z i))
  refine ⟨m, U, m', U', fun i => ⟨hm i, hm' i, hUz i, hU'z i,
    hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz (hkeep _ (hUz i)) (gτ _ (hUz i) (hUξ i)),
    hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz (hkeep _ (hU'z i)) (gτ _ (hU'z i) (hU'ξ i))⟩,
    ⟨fun i => ⟨cF' i, cG' i, ?_⟩, ?_⟩⟩
  · apply hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz (cG' i)
    show Desingularization.SemistableReduction.BallPresentations.gaussNorm w (C (m' i)⁻¹ * τ (m' i * U' i)) = 1
    rw [hG's, show Desingularization.SemistableReduction.BallPresentations.gaussNorm w (s' i * τ (U' i)) = Desingularization.SemistableReduction.BallPresentations.gaussNorm w (s' i) * Desingularization.SemistableReduction.BallPresentations.gaussNorm w (τ (U' i)) from
      (hG.gs_mul hN hSN (hs' i) (hkeep _ (hU'z i))).1, gaussNorm_eq_one_of_constantCoeff_eq_one hG hwz (hs' i) (hs'0 i),
      gτ _ (hU'z i) (hU'ξ i), one_mul]
  · intro D q hqz ⟨α₀, hα₀⟩ hdeg
    have hsupp : ∀ α ∈ q.support, ∀ i, α i ≤ D := fun α hα i =>
      (MvPolynomial.monomial_le_degreeOf i hα).trans (hdeg i)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = homogeneousForm q D E E' := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : MvPowerSeries σ K, B = ∏ i, τ (h i) ^ D := ⟨_, rfl⟩
    have hP : homogeneousForm q D (fun i => C (m i)⁻¹ * τ (m i * U i)) (fun i => C (m' i)⁻¹ * τ (m' i * U' i))
        = B * Q := by
      rw [hF', hG', homogeneousForm_mul_common_factor q D E E' (fun i => τ (h i)) hsupp, hB, hQ]
    have cP := hasCoeffsIn_hsum q D _ _ hqz cF' cG'
    apply hasUnitCoeff_of_gaussNorm_eq_one hG hN hwz cP
    rw [hP]
    have hμ0 : ∀ i, m i / a i ≠ 0 := fun i => div_ne_zero (hm0 i) (ha0 i)
    have hν0 : ∀ i, m' i / b i ≠ 0 := fun i => div_ne_zero (hm'0 i) (hb0 i)
    have hFE : (fun i => C (m i / a i) * E i) = fun i => C (a i)⁻¹ * τ (n i) := funext fun i => by
      rw [hE, ← mul_assoc, ← map_mul]
      have := hm0 i; have := ha0 i
      rw [show m i / a i * (m i)⁻¹ = (a i)⁻¹ by field_simp]
    have hGE : (fun i => C (m' i / b i) * E' i) = fun i => C (b i)⁻¹ * τ (d i) := funext fun i => by
      rw [hE', ← mul_assoc, ← map_mul]
      have := hm'0 i; have := hb0 i
      rw [show m' i / b i * (m' i)⁻¹ = (b i)⁻¹ by field_simp]
    have hμ1 : ∀ i, IsValueOne w (m i / a i)⁻¹ := fun i => by
      rw [inv_div, div_eq_mul_inv]
      refine ⟨w.R.mul_mem (hcond i).2.2.2.2.1.1 (hmU i).2.2, ?_⟩
      rw [w.mul _ (hcond i).2.2.2.2.1.1 _ (hmU i).2.2, hva,
        ← w.mul _ (hmU i).1 _ (hmU i).2.2, mul_inv_cancel₀ (hm0 i), w.one]
    have hν1 : ∀ i, IsValueOne w (m' i / b i)⁻¹ := fun i => by
      rw [inv_div, div_eq_mul_inv]
      refine ⟨w.R.mul_mem (hcond i).2.2.2.2.2.1.1 (hm'U i).2.2, ?_⟩
      rw [w.mul _ (hcond i).2.2.2.2.2.1.1 _ (hm'U i).2.2, hvb,
        ← w.mul _ (hm'U i).1 _ (hm'U i).2.2, mul_inv_cancel₀ (hm'0 i), w.one]
    have hκ : ∀ α, IsValueOne w (pairScale (fun i => m i / a i) (fun i => m' i / b i) D α)⁻¹ := fun α => by
      unfold pairScale
      rw [← Finset.prod_inv_distrib]
      exact isValueOne_prod _ _ fun i _ => by
        rw [mul_inv, ← inv_pow, ← inv_pow]; exact isValueOne_mul (isValueOne_pow (hμ1 i) _) (isValueOne_pow (hν1 i) _)
    have gQ : Desingularization.SemistableReduction.BallPresentations.gaussNorm w Q = 1 := by
      have := hind D (rescaleCoeffs q (fun i => m i / a i) (fun i => m' i / b i) D) (fun α => by
          rw [coeff_rescaleCoeffs]
          refine ⟨w.R.mul_mem (hzw (hqz α)) (hκ α).1, ?_⟩
          rw [w.mul _ (hzw (hqz α)) _ (hκ α).1, (hκ α).2, mul_one]
          exact (hwz.2 _ (hqz α)).1)
        ⟨α₀, by rw [coeff_rescaleCoeffs, w.mul _ (hzw (hqz α₀)) _ (hκ α₀).1, (hκ α₀).2, mul_one]; exact value_eq_one_of_isUnitIn hwz hα₀⟩
        (fun i => MvPolynomial.degreeOf_le_iff.2 fun β hβ => hsupp β (support_rescaleCoeffs_subset _ _ _ _ hβ) i)
      change Desingularization.SemistableReduction.BallPresentations.gaussNorm w (homogeneousForm (rescaleCoeffs q (fun i => m i / a i) (fun i => m' i / b i) D) D
        (fun i => C (a i)⁻¹ * τ (n i)) (fun i => C (b i)⁻¹ * τ (d i))) = 1 at this
      rw [← hFE, ← hGE, homogeneousForm_rescaleCoeffs q D E E' hμ0 hν0] at this
      rw [hQ]; exact this
    have hBτ : B = τ (∏ i, h i ^ D) := by rw [hB, map_prod]; simp_rw [map_pow]
    have hhD : (∏ i, h i ^ D) ∈ z := z.prod_mem fun i _ => z.pow_mem (hhz i) _
    have gB : Desingularization.SemistableReduction.BallPresentations.gaussNorm w B = 1 := by
      rw [hBτ]; exact gτ _ hhD (isUnitIn_prod _ _ fun i _ => isUnitIn_pow (hhξ i) _)
    have cB : HasCoeffsIn (z : Set K) B := by rw [hBτ]; exact hkeep _ hhD
    have hProdIsUnit : Desingularization.LogRegularModels.IsUnitIn w.R (∏ i, (m i * m' i) ^ D) :=
      isUnitIn_prod _ _ fun i _ => isUnitIn_pow (isUnitIn_mul (hmU i) (hm'U i)) _
    have hProdMulQ : C (∏ i, (m i * m' i) ^ D) * Q
        = homogeneousForm q D (fun i => C (m' i) * τ (n i)) (fun i => C (m i) * τ (d i)) := by
      have e1 : (fun i => C (m' i) * τ (n i)) = fun i => C (m i * m' i) * E i := funext fun i => by
        rw [hE, ← mul_assoc, ← map_mul]
        have := hm0 i
        rw [show m i * m' i * (m i)⁻¹ = m' i by field_simp]
      have e2 : (fun i => C (m i) * τ (d i)) = fun i => C (m i * m' i) * E' i := funext fun i => by
        rw [hE', ← mul_assoc, ← map_mul]
        have := hm'0 i
        rw [show m i * m' i * (m' i)⁻¹ = m i by field_simp]
      rw [e1, e2, homogeneousForm_mul_common_factor q D E E' (fun i => C (m i * m' i)) hsupp, hQ, map_prod]
      simp_rw [map_pow]
    have cMQ : HasCoeffsIn (z : Set K) (C (∏ i, (m i * m' i) ^ D) * Q) := by
      rw [hProdMulQ]
      exact hasCoeffsIn_hsum q D _ _ hqz (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hm'z i)) (hkeep _ (hcond i).1))
        (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hmz i)) (hkeep _ (hcond i).2.1))
    have cQw : HasCoeffsIn (w.R : Set K) Q := by
      rw [hQ]
      exact hasCoeffsIn_hsum q D _ _ (fun α => hzw (hqz α))
        (fun i => by
          rw [hE]; exact hasCoeffsIn_mul (hasCoeffsIn_C (hmU i).2.2) (hasCoeffsIn_mono hzw (hkeep _ (hcond i).1)))
        (fun i => by
          rw [hE']; exact hasCoeffsIn_mul (hasCoeffsIn_C (hm'U i).2.2) (hasCoeffsIn_mono hzw (hkeep _ (hcond i).2.1)))
    rw [gaussNorm_mul_of_hasCoeffsIn_C_mul hG hN hwz hProdIsUnit cMQ cB cQw, gB, gQ, one_mul]

end Desingularization.SemistableReduction.BallFamilies.PairScaling
