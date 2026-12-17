import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MonomialDenominators
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.Conductor
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Ideal R where
  carrier := {s | (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y ∈ R}
  zero_mem' := by simp
  add_mem' := fun ha hb => by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] at *
    exact R.add_mem ha hb
  smul_mem' := fun c s hs => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] at *
    exact R.mul_mem c.2 hs

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.mem_conductor (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (s : R) : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor R y ↔ (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y ∈ R :=
  Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor_component_mem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {n : Fin r → ℤ} (hy : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree y n)
    (s : R) (hs : s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor R y) (n' : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.subalgebraComponent hR n' s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor R y := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.mem_conductor, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.coe_subalgebraComponent]
  have h := hR _ hs (n' + n)
  have e := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) y n hy (n' + n)
  rw [add_sub_cancel_right] at e
  change _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y) (n' + n) ∈ R at h
  rw [e] at h
  exact h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.exists_mul_eq_of_integral_equation {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) [P.IsPrime]
    (L : Type*) [CommRing L] [Algebra A L] [IsDomain L] [IsLocalization.AtPrime L P] [IsIntegrallyClosed L] {z h : A} (hh0 : h ≠ 0) (N : ℕ) (a : Fin N → A)
    (hR0 : z ^ N + ∑ j : Fin N, a j * h ^ (N - (j : ℕ)) * z ^ (j : ℕ) = 0) :
    ∃ b : A, ∃ s : A, s ∉ P ∧ z * s = b * h := by
  have hinjL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L (M := P.primeCompl) (Ideal.primeCompl_le_nonZeroDivisors P)
  have hinjF : Function.Injective (algebraMap L (FractionRing L)) := IsFractionRing.injective L (FractionRing L)
  let φ : A →+* (FractionRing L) := (algebraMap L (FractionRing L)).comp (algebraMap A L)
  have hφ : Function.Injective φ := hinjF.comp hinjL
  have hφh : φ h ≠ 0 := by
    intro h0; exact hh0 (hφ (by rw [h0, map_zero]))
  set ξ : (FractionRing L) := φ z / φ h with hξ
  have hξh : ξ * φ h = φ z := div_mul_cancel₀ _ hφh
  have hξint : IsIntegral L ξ := by
    refine ⟨Polynomial.X ^ N + ∑ j : Fin N, Polynomial.C (algebraMap A L (a j)) * Polynomial.X ^ (j : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_C]
    have key : φ h ^ N * (ξ ^ N + ∑ j : Fin N, algebraMap L (FractionRing L) (algebraMap A L (a j)) * ξ ^ (j : ℕ)) = 0 := by
      have := congrArg φ hR0
      rw [map_zero] at this
      rw [← this]
      simp only [map_add, map_sum, map_mul, map_pow, mul_add]
      congr 1
      · rw [← mul_pow, mul_comm, hξh]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj : (j : ℕ) ≤ N := j.2.le
        rw [← pow_mul_pow_sub (φ h) hj, ← hξh, mul_pow]
        simp only [φ, RingHom.comp_apply]
        ring
    rcases mul_eq_zero.1 key with h0 | h0
    · exact absurd (pow_eq_zero_iff (n := N) (by
        intro hN; rw [hN, pow_zero] at h0; exact one_ne_zero h0) |>.1 h0) hφh
    · exact h0
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := L) (K := (FractionRing L))).1 hξint
  obtain ⟨⟨b, s⟩, hws⟩ := IsLocalization.mk'_surjective (S := L) P.primeCompl w
  have hs : φ s * ξ = φ b := by
    rw [← hw, ← hws]
    simp only [φ, RingHom.comp_apply, ← map_mul]
    rw [mul_comm, IsLocalization.mk'_spec]
  refine ⟨b, s, s.2, hφ ?_⟩
  rw [map_mul, map_mul, ← hξh, ← hs]; ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.mem_of_isIntegral (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hreg : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P → IsRegularLocalRing (Localization.AtPrime P))
    {n : Fin r → ℤ} {c : K} (hy : IsIntegral R (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    {m : Fin r → ℤ} {e : K} (he : e ≠ 0) (hh : (single m e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hz : (single m e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single n c ∈ R) : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
  classical
  set y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single n c with hydef
  have hyh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree y n := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _
  by_cases h1 : (1 : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor R y
  · rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.mem_conductor, Subalgebra.coe_one, one_mul] at h1; exact h1
  exfalso
  have hne : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor R y ≠ ⊤ := fun h => h1 (h ▸ Submodule.mem_top)
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal _ hne
  set P := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal hR M with hPdef
  have hPp : P.IsPrime := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.largestHomogeneousSubideal_isPrime hR hM.isPrime
  have hPh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.isHomogeneousIdeal_largestHomogeneousSubideal hR M
  have hJP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor R y ≤ P := by
    intro s hs
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_iff_subalgebraComponent_mem hR hPh]
    intro n'
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_largestHomogeneousSubideal hR (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_component n' _) (hJM (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor_component_mem R hR hyh s hs n'))
  have hh0' : (⟨single m e, hh⟩ : R) ≠ 0 := by
    intro h0
    have := congrArg Subtype.val h0
    simp only [ZeroMemClass.coe_zero, single_eq_zero] at this
    exact he this
  obtain ⟨p, hpm, hp⟩ := hy
  set N := p.natDegree
  have hsum : y ^ N + ∑ j : Fin N, ((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y ^ (j : ℕ) = 0 := by
    have h := hp
    rw [hpm.as_sum] at h
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Finset.sum_range] using h
  have hR0 : (⟨single m e * y, hz⟩ : R) ^ N + ∑ j : Fin N, p.coeff j * (⟨single m e, hh⟩ : R) ^ (N - (j : ℕ)) *
      (⟨single m e * y, hz⟩ : R) ^ (j : ℕ) = 0 := by
    apply Subtype.ext
    have e1 : (((⟨single m e * y, hz⟩ : R) ^ N + ∑ j : Fin N, p.coeff j * (⟨single m e, hh⟩ : R) ^ (N - (j : ℕ)) *
        (⟨single m e * y, hz⟩ : R) ^ (j : ℕ) : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        (single m e) ^ N * (y ^ N + ∑ j : Fin N, ((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y ^ (j : ℕ)) := by
      simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum,
        mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow]
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        have hj : (j : ℕ) ≤ N := j.2.le
        rw [mul_pow, ← pow_mul_pow_sub (single m e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) hj]
        ring
    rw [e1, hsum, mul_zero, ZeroMemClass.coe_zero]
  have : IsRegularLocalRing (Localization.AtPrime P) := hreg P hPh
  have : IsIntegrallyClosed (Localization.AtPrime P) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  obtain ⟨a, s, hsP, hRel⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.exists_mul_eq_of_integral_equation P (Localization.AtPrime P) hh0' N (fun j => p.coeff j) hR0
  have hsy : (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y = (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    have := congrArg Subtype.val hRel
    simp only [Subalgebra.coe_mul] at this
    have hinv : (single (-m) e⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m e = 1 := by
      rw [single_mul_single, neg_add_cancel, inv_mul_cancel₀ he, one_def]
    calc (s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y = (single (-m) e⁻¹ * single m e) * ((s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y) := by rw [hinv, one_mul]
      _ = single (-m) e⁻¹ * (single m e * y * s) := by ring
      _ = single (-m) e⁻¹ * ((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single m e) := by rw [this]
      _ = (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by rw [mul_comm (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), ← mul_assoc, hinv, one_mul]
  have hsJ : (s : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.conductor R y := by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.mem_conductor, hsy]; exact a.2
  exact hsP (hJP hsJ)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.Conductor
