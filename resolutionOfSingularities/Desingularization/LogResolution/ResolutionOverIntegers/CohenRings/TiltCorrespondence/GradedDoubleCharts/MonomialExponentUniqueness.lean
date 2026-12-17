import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DivisibilityIn
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ClosedUnitBall
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.le_exponent_of_pow_dividesIn_mul_prod_pow {ι : Type*} [DecidableEq ι] (f : ι → K) (hf : ∀ i, f i ∈ R) (s : Finset ι)
    (hP : ∀ i ∈ s, IsPrimeElementIn R (f i)) (hnu : ∀ i ∈ s, ¬ IsUnitIn R (f i))
    (hna : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ DividesIn R (f i) (f j)) {u : K} (hu : IsUnitIn R u) (e : ι → ℕ) {i₀ : ι}
    (hi₀ : i₀ ∈ s) (n : ℕ) (h : DividesIn R (f i₀ ^ n) (u * ∏ i ∈ s, f i ^ e i)) : n ≤ e i₀ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c, hc, hce⟩ := h
  have hf0 : f i₀ ≠ 0 := (hP i₀ hi₀).2.1
  set P' := ∏ i ∈ s.erase i₀, f i ^ e i with hP'
  have hsplit : ∏ i ∈ s, f i ^ e i = f i₀ ^ e i₀ * P' :=
    (Finset.mul_prod_erase s (fun i => f i ^ e i) hi₀).symm
  have hn : n = e i₀ + 1 + (n - e i₀ - 1) := by omega
  have key : u * P' = (c * f i₀ ^ (n - e i₀ - 1)) * f i₀ := by
    have h1 : f i₀ ^ e i₀ * (u * P') = f i₀ ^ e i₀ * ((c * f i₀ ^ (n - e i₀ - 1)) * f i₀) := by
      have h2 : u * (f i₀ ^ e i₀ * P') = c * f i₀ ^ n := by rw [← hsplit]; exact hce
      rw [hn, pow_add, pow_add, pow_one] at h2
      linear_combination h2
    exact mul_left_cancel₀ (pow_ne_zero _ hf0) h1
  have hP'R : P' ∈ R := prod_mem fun i _ => pow_mem (hf i) _
  rcases (hP i₀ hi₀).2.2 u hu.1 P' hP'R ⟨_, mul_mem hc (pow_mem (hf i₀) _), key⟩ with
    ⟨d, hd, hud⟩ | hdv
  · apply hnu i₀ hi₀
    apply isUnitIn_of_dividesIn_one (hf i₀)
    refine ⟨d * u⁻¹, mul_mem hd hu.2.2, ?_⟩
    rw [mul_right_comm, ← hud, mul_inv_cancel₀ hu.2.1]
  · obtain ⟨j, hj, -, hdj⟩ := exists_dividesIn_of_dividesIn_prod_pow (hP i₀ hi₀) (hnu i₀ hi₀) f e hf (s.erase i₀) hdv
    exact hna i₀ hi₀ j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm hdj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.pow_dividesIn_mul_prod_pow {ι : Type*} [DecidableEq ι] (f : ι → K) (hf : ∀ i, f i ∈ R) (s : Finset ι) {u : K}
    (hu : u ∈ R) (e : ι → ℕ) {i₀ : ι} (hi₀ : i₀ ∈ s) : DividesIn R (f i₀ ^ e i₀) (u * ∏ i ∈ s, f i ^ e i) := by
  refine ⟨u * ∏ i ∈ s.erase i₀, f i ^ e i, mul_mem hu (prod_mem fun i _ => pow_mem (hf i) _), ?_⟩
  rw [← Finset.mul_prod_erase s (fun i => f i ^ e i) hi₀]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm.exponent_eq_of_unit_mul_prod_pow_eq {ι : Type*} [DecidableEq ι] (f : ι → K) (hf : ∀ i, f i ∈ R) (s : Finset ι)
    (hP : ∀ i ∈ s, IsPrimeElementIn R (f i)) (hnu : ∀ i ∈ s, ¬ IsUnitIn R (f i))
    (hna : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ DividesIn R (f i) (f j)) {u u' : K} (hu : IsUnitIn R u) (hu' : IsUnitIn R u')
    (e e' : ι → ℕ) (h : u * ∏ i ∈ s, f i ^ e i = u' * ∏ i ∈ s, f i ^ e' i) : ∀ i ∈ s, e i = e' i := by
  intro i hi
  apply le_antisymm
  · exact le_exponent_of_pow_dividesIn_mul_prod_pow f hf s hP hnu hna hu' e' hi _ (h ▸ pow_dividesIn_mul_prod_pow f hf s hu.1 e hi)
  · exact le_exponent_of_pow_dividesIn_mul_prod_pow f hf s hP hnu hna hu e hi _ (h.symm ▸ pow_dividesIn_mul_prod_pow f hf s hu'.1 e' hi)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TorsorProductForm
