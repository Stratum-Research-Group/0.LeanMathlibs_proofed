import Desingularization.FunctorialResolution.GradedLaurentCharts.ConstantFieldAndNormality
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MonomialDenominators
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.degree_zero_outside_of_isIntegral (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (Dset : Finset (Fin r))
    (hw : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0)
    {n : Fin r → ℤ} {c : K} (hc : c ≠ 0) (hy : IsIntegral R (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : ∀ D ∉ Dset, n D = 0 := by
  intro D hD
  by_contra hnD
  obtain ⟨p, hpm, hp⟩ := hy
  set N := p.natDegree
  set y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single n c with hydef
  have hsum : y ^ N + ∑ j : Fin N, ((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y ^ (j : ℕ) = 0 := by
    have h := hp
    rw [hpm.as_sum] at h
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Finset.sum_range] using h
  have hyj : ∀ j : ℕ, y ^ j = single (j • n) (c ^ j) := fun j => by rw [hydef, single_pow]
  have hterm : ∀ j : Fin N, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * y ^ (j : ℕ)) (N • n) = 0 := by
    intro j
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous _ _ ((j : ℕ) • n) (by rw [hyj]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _)]
    have hz : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (N • n - (j : ℕ) • n) = 0 := by
      by_contra hne
      have hmem : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component ((p.coeff j : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (N • n - (j : ℕ) • n) ∈ R := hR _ (p.coeff j).2 _
      have h0 := hw _ hmem _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ _) hne D hD
      have hj := j.2
      simp only [Pi.sub_apply, nsmul_eq_mul] at h0
      have : ((N : ℤ) - (j : ℕ)) * n D = 0 := by rw [sub_mul]; exact h0
      rcases mul_eq_zero.1 this with h | h
      · have : (N : ℤ) = (j : ℕ) := by linarith
        omega
      · exact hnD h
    rw [hz, zero_mul]
  have h := congrArg (fun z => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component z (N • n)) hsum
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_sum, hterm, Finset.sum_const_zero, add_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero] at h
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ _ (by rw [hyj]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_single _ _), hyj, single_eq_zero] at h
  exact hc (pow_eq_zero_iff (n := N) (by
    intro hN0
    rw [hN0, pow_zero] at h
    exact one_ne_zero h) |>.1 h)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.single_sum_coordinates_mem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Dset : Finset (Fin r)) (hu : ∀ D ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (e : Fin r → ℕ) : (single (∑ D ∈ Dset, e D • (Pi.single D (1 : ℤ) : Fin r → ℤ)) (1 : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
  classical
  have : ∀ s ⊆ Dset, (single (∑ D ∈ s, e D • (Pi.single D (1 : ℤ) : Fin r → ℤ)) (1 : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty, ← one_def]; exact R.one_mem
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, ← mul_one (1 : K), ← single_mul_single]
      refine R.mul_mem ?_ (ih (fun x hx => hs (Finset.mem_insert_of_mem hx)))
      have h1 : (single (e a • (Pi.single a (1 : ℤ) : Fin r → ℤ)) (1 : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate a ^ e a := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, single_pow, one_pow]
      rw [h1]; exact R.pow_mem (hu a (hs (Finset.mem_insert_self a s))) _
  exact this Dset subset_rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.sum_single_apply (Dset : Finset (Fin r)) (e : Fin r → ℕ) (D : Fin r) :
    (∑ D' ∈ Dset, e D' • (Pi.single D' (1 : ℤ) : Fin r → ℤ)) D = if D ∈ Dset then (e D : ℤ) else 0 := by
  classical
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_eq_mul, mul_one]
  rw [Finset.sum_ite_eq]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.exists_monomial_denominator (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Dset : Finset (Fin r)) (hu : ∀ D ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (hF : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasFullConstantField R) {n : Fin r → ℤ} (hn : ∀ D ∉ Dset, n D = 0) (c : K) :
    ∃ m : Fin r → ℤ, ∃ e : K, e ≠ 0 ∧ (single m e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R ∧ (single m e : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single n c ∈ R := by
  classical
  obtain ⟨a, ha, b, hb, hb0, hab⟩ := hF c
  have hbe : b = single 0 (b.coeff 0) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous b 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.homogeneous_zero_of_mem_constants hb.2)
  have hb00 : b.coeff 0 ≠ 0 := by
    intro h; apply hb0; rw [hbe, h, single_zero]
  set w0 : Fin r → ℤ := ∑ D ∈ Dset, (-n D).toNat • (Pi.single D (1 : ℤ) : Fin r → ℤ) with hw0
  set nu : Fin r → ℤ := ∑ D ∈ Dset, (n D).toNat • (Pi.single D (1 : ℤ) : Fin r → ℤ) with hnu
  have hsum : w0 + n = nu := by
    funext D
    rw [Pi.add_apply, hw0, hnu, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.sum_single_apply, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.sum_single_apply]
    split_ifs with hD
    · have := Int.toNat_sub_toNat_neg (n D)
      omega
    · rw [hn D hD, zero_add]
  refine ⟨w0, b.coeff 0, hb00, ?_, ?_⟩
  · have : (single w0 (b.coeff 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = b * single w0 1 := by
      rw [hbe, single_mul_single, zero_add, mul_one]
      simp
    rw [this]; exact R.mul_mem hb.1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.single_sum_coordinates_mem R Dset hu _)
  · have : (single w0 (b.coeff 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single n c = a * single nu 1 := by
      rw [← hab, hbe, single_mul_single, single_mul_single, single_mul_single, hsum]
      simp [mul_comm]
    rw [this]; exact R.mul_mem ha.1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.single_sum_coordinates_mem R Dset hu _)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MonomialDenominators
