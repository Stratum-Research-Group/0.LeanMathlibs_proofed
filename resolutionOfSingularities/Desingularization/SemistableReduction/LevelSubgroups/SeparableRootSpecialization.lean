import Desingularization.SemistableReduction.LevelSubgroups.NonvanishingSpecializations
universe u

namespace Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
open Polynomial

lemma exists_eval_eq_zero_of_aeval_eq_zero_of_isSeparable {κ F K : Type u} [Field κ] [IsSepClosed κ] [Field F] [Algebra κ F]
    (C : Subalgebra κ F) {σ : Type*} (e : MvPolynomial σ κ ≃ₐ[κ] C) [IsIntegrallyClosed C]
    [Field K] [Algebra C K] [IsFractionRing C K] [Algebra K F] [IsScalarTower C K F]
    (θ : F) (hθ : IsIntegral C θ) (hsθ : IsSeparable K θ)
    {ι : Type*} [Fintype ι] (z : ι → F) (hz : ∀ i, ∃ P : K[X], aeval θ P = z i) :
    ∃ c : ι → κ, ∀ P : MvPolynomial ι κ, MvPolynomial.aeval z P = 0 →
      MvPolynomial.eval c P = 0 := by
  classical
  haveI := infinite_of_isSepClosed κ
  set G := minpoly C θ with hG
  obtain ⟨U, V, D, hD, hUV⟩ := exists_mul_add_mul_derivative_eq_C_of_separable (K := K) G (by
    rw [hG, ← minpoly.isIntegrallyClosed_eq_field_fractions' K hθ]; exact hsθ)
  choose P hP using hz
  choose b hbmem hb using fun i =>
    IsLocalization.integerNormalization_spec (nonZeroDivisors C) (P i)
  set Q : ι → C[X] := fun i => IsLocalization.integerNormalization (nonZeroDivisors C) (P i)
  have hQ : ∀ i, aeval θ (Q i) = algebraMap C F (b i) * z i := by
    intro i
    rw [← Polynomial.aeval_map_algebraMap K, hb i, ← IsScalarTower.algebraMap_smul K (b i) (P i),
      map_smul, hP i, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have hb0 : ∀ i, b i ≠ 0 := fun i => nonZeroDivisors.ne_zero (hbmem i)
  have hinjCF : Function.Injective (algebraMap C F) := Subtype.val_injective
  obtain ⟨χ, hχ⟩ := exists_algHom_apply_ne_zero_of_ne_zero e (D * ∏ i, b i)
    (mul_ne_zero hD (Finset.prod_ne_zero_iff.2 fun i _ => hb0 i))
  rw [map_mul, map_prod] at hχ
  have hχD : χ D ≠ 0 := left_ne_zero_of_mul hχ
  have hχb : ∀ i, χ (b i) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hχ) i (Finset.mem_univ i)
  set Gχ := G.map χ.toRingHom
  have hmon : Gχ.Monic := (minpoly.monic hθ).map _
  have hdeg : Gχ.degree ≠ 0 := by
    rw [degree_eq_natDegree hmon.ne_zero, (minpoly.monic hθ).natDegree_map]
    have := minpoly.natDegree_pos hθ
    exact_mod_cast this.ne'
  have hsepχ : Gχ.Separable := by
    have h1 := congrArg (Polynomial.map χ.toRingHom) hUV
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h1
    refine ⟨Polynomial.C (χ D)⁻¹ * U.map χ.toRingHom, Polynomial.C (χ D)⁻¹ * V.map χ.toRingHom, ?_⟩
    calc Polynomial.C (χ D)⁻¹ * U.map χ.toRingHom * Gχ +
          Polynomial.C (χ D)⁻¹ * V.map χ.toRingHom * derivative Gχ
        = Polynomial.C (χ D)⁻¹ * (U.map χ.toRingHom * Gχ + V.map χ.toRingHom * derivative Gχ) := by
          ring
      _ = 1 := by
          rw [h1, ← Polynomial.C_mul]
          simp [hχD]
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root Gχ hdeg hsepχ
  let β : C[X] →+* κ := Polynomial.eval₂RingHom χ.toRingHom r
  have hker : ∀ H : C[X], aeval θ H = 0 → β H = 0 := by
    intro H hH
    obtain ⟨H', rfl⟩ := minpoly.isIntegrallyClosed_dvd hθ hH
    have : β G = 0 := by
      show Polynomial.eval₂ χ.toRingHom r G = 0
      rw [← Polynomial.eval_map]; exact hr
    rw [map_mul, this, zero_mul]
  refine ⟨fun i => β (Q i) / χ (b i), ?_⟩
  intro Pm hPm
  obtain ⟨H, hH⟩ := exists_eq_prod_pow_totalDegree_mul_aeval_div (R := C[X]) Pm Q (fun i => Polynomial.C (b i))
  have hF := hH F (aeval θ).toRingHom (fun k => by
      simp [Polynomial.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
    (fun i => by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      exact fun h => hb0 i (hinjCF (by rw [h, map_zero])))
  have hzi : ∀ i, (aeval θ).toRingHom (Q i) / (aeval θ).toRingHom (Polynomial.C (b i)) = z i := by
    intro i
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, hQ]
    have : algebraMap C F (b i) ≠ 0 := fun h => hb0 i (hinjCF (by rw [h, map_zero]))
    field_simp
  simp only [hzi, hPm, mul_zero] at hF
  have hβ := hH κ β (fun k => by
      simp [β, Polynomial.algebraMap_apply]) (fun i => by simpa [β] using hχb i)
  rw [hker H hF] at hβ
  have hprod : (∏ i, β (Polynomial.C (b i)) ^ Pm.totalDegree) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (by simpa [β] using hχb i)
  have hβ' := (mul_eq_zero.1 hβ.symm).resolve_left hprod
  rw [← MvPolynomial.coe_aeval_eq_eval]
  simpa [β] using hβ'

end Desingularization.SemistableReduction.AnalyticFrames.SeparableHomSpecialization
