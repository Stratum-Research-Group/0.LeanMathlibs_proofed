import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.CoordinateValueComparison
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.DividesIn (R : Subalgebra k K) (y z : K) : Prop := ∃ c ∈ R, z = c * y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.isUnitIn_of_dividesIn_one {y : K} (hy : y ∈ R) (h : DividesIn R y 1) : IsUnitIn R y := by
  obtain ⟨c, hc, e⟩ := h
  have hy0 : y ≠ 0 := by rintro rfl; simp at e
  refine ⟨hy, hy0, ?_⟩
  have : y⁻¹ = c := (eq_inv_of_mul_eq_one_left e.symm).symm
  rw [this]; exact hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.ne_zero_and_dividesIn_of_dividesIn_pow {y f : K} (hP : IsPrimeElementIn R y) (hnu : ¬ IsUnitIn R y) (hf : f ∈ R) :
    ∀ e : ℕ, DividesIn R y (f ^ e) → e ≠ 0 ∧ DividesIn R y f := by
  intro e
  induction e with
  | zero => intro h; exact absurd (isUnitIn_of_dividesIn_one hP.1 (by simpa using h)) hnu
  | succ e ih =>
    intro h
    obtain ⟨c, hc, he⟩ := h
    rcases hP.2.2 (f ^ e) (pow_mem hf e) f hf ⟨c, hc, by rw [← pow_succ]; exact he⟩ with h1 | h1
    · exact ⟨Nat.succ_ne_zero e, (ih h1).2⟩
    · exact ⟨Nat.succ_ne_zero e, h1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.exists_dividesIn_of_dividesIn_prod_pow {ι : Type*} [DecidableEq ι] {y : K} (hP : IsPrimeElementIn R y) (hnu : ¬ IsUnitIn R y) (f : ι → K)
    (e : ι → ℕ) (hf : ∀ i, f i ∈ R) (s : Finset ι) :
    DividesIn R y (∏ i ∈ s, f i ^ e i) → ∃ i ∈ s, e i ≠ 0 ∧ DividesIn R y (f i) := by
  induction s using Finset.induction_on with
  | empty => intro h; exact absurd (isUnitIn_of_dividesIn_one hP.1 (by simpa using h)) hnu
  | insert i s hi ih =>
    intro h
    rw [Finset.prod_insert hi] at h
    obtain ⟨c, hc, he⟩ := h
    have hsR : ∏ j ∈ s, f j ^ e j ∈ R := prod_mem fun j _ => pow_mem (hf j) _
    rcases hP.2.2 _ (pow_mem (hf i) _) _ hsR ⟨c, hc, he⟩ with h1 | h1
    · exact ⟨i, Finset.mem_insert_self _ _, ne_zero_and_dividesIn_of_dividesIn_pow hP hnu (hf i) _ h1⟩
    · obtain ⟨j, hj, h2⟩ := ih h1
      exact ⟨j, Finset.mem_insert_of_mem hj, h2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.exists_isUnitIn_eq_mul_of_dividesIn {y z : K} (hy : y ∈ R) (hnu : ¬ IsUnitIn R y) (hz : IsPrimeElementIn R z) (h : DividesIn R y z) :
    ∃ v, IsUnitIn R v ∧ z = v * y := by
  obtain ⟨c, hc, e⟩ := h
  have hz0 := hz.2.1
  have hy0 : y ≠ 0 := by rintro rfl; simp at e; exact hz0 e
  rcases hz.2.2 c hc y hy ⟨1, one_mem _, by rw [one_mul, e]⟩ with ⟨d, hd, hcd⟩ | ⟨d, hd, hyd⟩
  · exfalso; apply hnu
    refine ⟨hy, hy0, ?_⟩
    have : y⁻¹ = d := by
      have h1 : z = d * z * y := by rw [← hcd]; exact e
      have h2 : z * 1 = z * (d * y) := by rw [mul_one]; nth_rewrite 1 [h1]; ring
      exact (eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hz0 h2).symm).symm
    rw [this]; exact hd
  · refine ⟨c, ⟨hc, ?_, ?_⟩, e⟩
    · rintro rfl; simp at e; exact hz0 e
    · have h1 : z = c * d * z := by rw [mul_assoc, ← hyd]; exact e
      have h2 : c * d = 1 := by
        have : z * 1 = z * (c * d) := by rw [mul_one]; nth_rewrite 1 [h1]; ring
        exact (mul_left_cancel₀ hz0 this).symm
      have : c⁻¹ = d := (eq_inv_of_mul_eq_one_right h2).symm
      rw [this]; exact hd

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
