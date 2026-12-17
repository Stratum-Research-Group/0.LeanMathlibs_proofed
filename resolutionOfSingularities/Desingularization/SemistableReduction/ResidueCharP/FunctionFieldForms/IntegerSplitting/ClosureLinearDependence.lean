import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.ClosurePolynomial
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FiniteUniformizedExtension
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.LinearDependenceAeval
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
open MvPolynomial
theorem exists_common_denominator_subring_closure {K : Type*} [Field K] (s : Set K) {m : ℕ} (f : Fin m → K) (hf : ∀ i, f i ∈ Subfield.closure s) :
    ∃ D ∈ Subring.closure s, D ≠ 0 ∧ ∀ i, f i * D ∈ Subring.closure s := by
  classical
  have one : ∀ i, ∃ z ∈ Subring.closure s, z ≠ 0 ∧ f i * z ∈ Subring.closure s := by
    intro i
    obtain ⟨y, hy, z, hz, hyz⟩ := (Subfield.mem_closure_iff).mp (hf i)
    rw [← hyz]
    by_cases h0 : z = 0
    · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
      rw [h0, div_zero, zero_mul]
      exact zero_mem _
    · refine ⟨z, hz, h0, ?_⟩
      rw [div_mul_cancel₀ y h0]
      exact hy
  choose z hz hz0 hfz using one
  refine ⟨∏ i, z i, prod_mem fun i _ => hz i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hz0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i), ← mul_assoc]
  exact mul_mem (hfz i) (prod_mem fun j _ => hz j)

theorem exists_linearDependence_over_subfield_of_mem_closure {Eb K : Type*} [Field Eb] [Field K] [Algebra Eb K]
    (E : Subfield Eb) {n m r : ℕ} (x : Fin n → K) (G : Fin r → MvPolynomial (Fin n) E)
    (hG : RingHom.ker (aeval x : MvPolynomial (Fin n) Eb →ₐ[Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap E Eb) (G j)))
    (f : Fin m → K) (hf : ∀ i, f i ∈ Subfield.closure (algebraMap Eb K '' (E : Set Eb) ∪ Set.range x))
    (c : Fin m → Eb) (hs : ∑ i, algebraMap Eb K (c i) * f i = 0) (hc : ∃ i, c i ≠ 0) :
    ∃ e : Fin m → E, (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap Eb K (e i : Eb) * f i = 0 := by
  obtain ⟨D, _, hD0, hfD⟩ := exists_common_denominator_subring_closure _ f hf
  choose P hP using fun i => exists_mvPolynomial_aeval_eq_of_mem_closure E x (hfD i)
  have hs' : ∑ i, algebraMap Eb K (c i) * aeval x (map (algebraMap E Eb) (P i)) = 0 := by
    simp only [hP]
    have hsum : (∑ i, algebraMap Eb K (c i) * (f i * D))
        = (∑ i, algebraMap Eb K (c i) * f i) * D := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hs, zero_mul]
  obtain ⟨e, he0, hes⟩ := exists_linearDependence_over_subfield_aeval E x G hG P c hs' hc
  refine ⟨e, he0, ?_⟩
  have hmul : (∑ i, algebraMap Eb K (e i : Eb) * f i) * D = 0 := by
    rw [← hes, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hP]; ring
  exact (mul_eq_zero.mp hmul).resolve_right hD0
end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
