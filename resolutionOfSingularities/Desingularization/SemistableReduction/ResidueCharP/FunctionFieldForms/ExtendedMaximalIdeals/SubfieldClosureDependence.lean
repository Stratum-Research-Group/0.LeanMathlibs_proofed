import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ClosureAeval
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.KernelSpanDependence
namespace Desingularization.SemistableReduction.LevelIdeals
open MvPolynomial
theorem exists_forall_mul_mem_subringClosure_of_mem_subfieldClosure {K : Type*} [Field K] (s : Set K) {m : ℕ} (f : Fin m → K) (hf : ∀ i, f i ∈ Subfield.closure s) :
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
    · exact ⟨z, hz, h0, by rw [div_mul_cancel₀ y h0]; exact hy⟩
  choose z hz hz0 hfz using one
  refine ⟨∏ i, z i, prod_mem fun i _ => hz i,
    Finset.prod_ne_zero_iff.mpr fun i _ => hz0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ z (Finset.mem_univ i), ← mul_assoc]
  exact mul_mem (hfz i) (prod_mem fun j _ => hz j)

theorem exists_ne_zero_sum_mul_eq_zero_of_mem_closure_adjoin {Eb K : Type*} [Field Eb] [Field K] [Algebra Eb K]
    (E : Subfield Eb) {n m r : ℕ} (x : Fin n → K) (G : Fin r → MvPolynomial (Fin n) E)
    (hG : RingHom.ker (aeval x : MvPolynomial (Fin n) Eb →ₐ[Eb] K) =
      Ideal.span (Set.range fun j => map (algebraMap E Eb) (G j)))
    (f : Fin m → K) (hf : ∀ i, f i ∈ Subfield.closure (algebraMap Eb K '' (E : Set Eb) ∪ Set.range x))
    (c : Fin m → Eb) (hs : ∑ i, algebraMap Eb K (c i) * f i = 0) (hc : ∃ i, c i ≠ 0) :
    ∃ e : Fin m → E, (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap Eb K (e i : Eb) * f i = 0 := by
  obtain ⟨D, _, hD0, hfD⟩ := exists_forall_mul_mem_subringClosure_of_mem_subfieldClosure _ f hf
  choose P hP using fun i => exists_aeval_map_eq_of_mem_closure E x (hfD i)
  have hs' : ∑ i, algebraMap Eb K (c i) * aeval x (map (algebraMap E Eb) (P i)) = 0 := by
    simp only [hP]
    rw [show (∑ i, algebraMap Eb K (c i) * (f i * D)) = (∑ i, algebraMap Eb K (c i) * f i) * D by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring, hs, zero_mul]
  obtain ⟨e, he0, hes⟩ := exists_ne_zero_sum_mul_aeval_eq_zero_of_ker_eq_span E x G hG P c hs' hc
  refine ⟨e, he0, ?_⟩
  have h : (∑ i, algebraMap Eb K (e i : Eb) * f i) * D = 0 := by
    rw [← hes, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [hP]; ring
  exact (mul_eq_zero.mp h).resolve_right hD0
end Desingularization.SemistableReduction.LevelIdeals
