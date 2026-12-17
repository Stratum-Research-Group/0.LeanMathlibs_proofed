import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
open MvPolynomial
theorem exists_linearDependence_over_subfield_aeval {Eb K : Type*} [Field Eb] [Field K] [Algebra Eb K]
    (E : Subfield Eb) {n m r : ℕ} (x : Fin n → K) (G : Fin r → MvPolynomial (Fin n) E)
    (hG : RingHom.ker (aeval x : MvPolynomial (Fin n) Eb →ₐ[Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap E Eb) (G j)))
    (P : Fin m → MvPolynomial (Fin n) E) (c : Fin m → Eb)
    (hs : ∑ i, algebraMap Eb K (c i) * aeval x (map (algebraMap E Eb) (P i)) = 0) (hc : ∃ i, c i ≠ 0) :
    ∃ e : Fin m → E, (∃ i, e i ≠ 0) ∧
      ∑ i, algebraMap Eb K (e i : Eb) * aeval x (map (algebraMap E Eb) (P i)) = 0 := by
  obtain ⟨i0, hi0⟩ := hc
  have hφ : ¬ ∀ φ : Module.Dual E Eb, φ (c i0) = 0 :=
    fun h => hi0 ((Module.forall_dual_apply_eq_zero_iff E (c i0)).mp h)
  push Not at hφ
  obtain ⟨φ, hφ0⟩ := hφ
  let Φ : MvPolynomial (Fin n) Eb → MvPolynomial (Fin n) E :=
    fun a => ∑ mm ∈ a.support, monomial mm (φ (coeff mm a))
  have hco : ∀ a mm, coeff mm (Φ a) = φ (coeff mm a) := by
    intro a mm
    simp only [Φ, coeff_sum, coeff_monomial]
    by_cases h : mm ∈ a.support
    · simp [h]
    · simp [h, Finset.sum_ite_eq']; simp [mem_support_iff] at h; simp [h]
  have hsum : ∀ (f : Fin r → MvPolynomial (Fin n) Eb), Φ (∑ j, f j) = ∑ j, Φ (f j) := by
    intro f; ext mm; simp [hco, coeff_sum, map_sum]
  have hsum' : ∀ (f : Fin m → MvPolynomial (Fin n) Eb), Φ (∑ j, f j) = ∑ j, Φ (f j) := by
    intro f; ext mm; simp [hco, coeff_sum, map_sum]
  have hmul : ∀ a (Q : MvPolynomial (Fin n) E), Φ (a * map (algebraMap E Eb) Q) = Φ a * Q := by
    intro a Q; ext mm
    rw [hco, coeff_mul, coeff_mul, map_sum φ]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [hco, coeff_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hC : ∀ b : Eb, Φ (C b) = C (φ b) := by
    intro b; ext mm; rw [hco, coeff_C, coeff_C]; split_ifs <;> simp
  have hA : (∑ i, C (c i) * map (algebraMap E Eb) (P i)) ∈
      RingHom.ker (aeval x : MvPolynomial (Fin n) Eb →ₐ[Eb] K) := by
    rw [RingHom.mem_ker]; simpa [map_sum, aeval_C] using hs
  rw [hG] at hA
  obtain ⟨H, hH⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hA
  have hid : ∑ i, C (φ (c i)) * P i = ∑ j, Φ (H j) * G j := by
    have := congrArg Φ hH
    rw [hsum, hsum'] at this
    simp only [hmul, hC] at this
    exact this.symm
  refine ⟨fun i => φ (c i), ⟨i0, hφ0⟩, ?_⟩
  have hGz : ∀ j, aeval x (map (algebraMap E Eb) (G j)) = 0 := by
    intro j
    have : map (algebraMap E Eb) (G j) ∈ RingHom.ker (aeval x : MvPolynomial (Fin n) Eb →ₐ[Eb] K) := by
      rw [hG]; exact Ideal.subset_span ⟨j, rfl⟩
    simpa [RingHom.mem_ker] using this
  have := congrArg (fun q => aeval x (map (algebraMap E Eb) q)) hid
  simp only [map_sum, map_mul, map_C, aeval_C, hGz, mul_zero, Finset.sum_const_zero] at this
  exact this
end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
