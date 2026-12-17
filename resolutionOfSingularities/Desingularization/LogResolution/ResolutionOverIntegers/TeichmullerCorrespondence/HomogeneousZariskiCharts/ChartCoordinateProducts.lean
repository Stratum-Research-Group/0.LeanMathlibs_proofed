import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ProductChartMixedLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartCoordinateChange
import Mathlib.RingTheory.RingHom.EssFiniteType
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
open MvPolynomial

section
variable {T : Type*} [DecidableEq T] [Fintype T] {r : ℕ} {I : Finset (Fin r)} {J : Finset T}
  (μ : {i // i ∈ I} ≃ {l // l ∈ J})

theorem map_chartCoordValue {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (t : T → R) (z : Fin r → R)
    (v : Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I}) : φ (chartCoordValue μ t z v) = chartCoordValue μ (fun l => φ (t l)) (fun i => φ (z i)) v := by
  rcases v with i | l | i
  · by_cases hi : i ∈ I <;> simp [chartCoordValue, hi]
  · simp [chartCoordValue]
  · simp [chartCoordValue]

theorem prod_chartCoordValue_pow_sumElim_zero {R : Type*} [CommRing R] {n : ℕ} (e : Fin n ≃ Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I}) (t : T → R)
    (z : Fin r → R) (α : Fin r → ℕ) :
    ∏ k, chartCoordValue μ t z (e k) ^ Sum.elim α (fun _ => 0) (e k) = ∏ i, chartCoordValue μ t z (Sum.inl i) ^ α i := by
  rw [Equiv.prod_comp e (fun v => chartCoordValue μ t z v ^ Sum.elim α (fun _ => 0) v), Fintype.prod_sum_type]
  simp

theorem prod_chartCoordValue_inl_pow {R : Type*} [CommRing R] (t : T → R) (z : Fin r → R) (α : Fin r → ℕ) (α₁ : T → ℕ)
    (hαm : ∀ i (hi : i ∈ I), α₁ (μ ⟨i, hi⟩).1 = α i) :
    ∏ i, chartCoordValue μ t z (Sum.inl i) ^ α i = (∏ l ∈ J, t l ^ α₁ l) * ∏ i, z i ^ α i := by
  have e1 : ∀ i, chartCoordValue μ t z (Sum.inl i) ^ α i =
      (if hi : i ∈ I then t (μ ⟨i, hi⟩).1 ^ α i else 1) * z i ^ α i := by
    intro i
    by_cases hi : i ∈ I <;> simp [chartCoordValue, hi, mul_pow]
  rw [Finset.prod_congr rfl (fun i _ => e1 i), Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_coe_sort J, ← Equiv.prod_comp μ]
  rw [← Finset.prod_mul_prod_compl I]
  have e2 : ∏ i ∈ Iᶜ, (if hi : i ∈ I then t (μ ⟨i, hi⟩).1 ^ α i else 1) = 1 :=
    Finset.prod_eq_one fun i hi => by rw [dif_neg (Finset.mem_compl.1 hi)]
  rw [e2, mul_one, ← Finset.prod_coe_sort I]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dif_pos i.2, hαm i.1 i.2]

theorem prod_chartCoordValue_pow_mul_inv_unit {R : Type*} [CommRing R] (t : T → R) (z : Fin r → R) (α : Fin r → ℕ) (α₁ : T → ℕ) (g : R)
    (hαm : ∀ i (hi : i ∈ I), α₁ (μ ⟨i, hi⟩).1 = α i) (W : Rˣ) (hW : (W : R) = ∏ i, z i ^ α i) :
    (∏ i, chartCoordValue μ t z (Sum.inl i) ^ α i) * (g * (∏ l ∈ Jᶜ, t l ^ α₁ l) * ((W⁻¹ : Rˣ) : R)) =
      (∏ l, t l ^ α₁ l) * g := by
  rw [prod_chartCoordValue_inl_pow μ t z α α₁ hαm, ← hW, ← Finset.prod_mul_prod_compl J (fun l => t l ^ α₁ l)]
  have h1 : (W : R) * ((W⁻¹ : Rˣ) : R) = 1 := Units.mul_inv W
  linear_combination ((∏ l ∈ J, t l ^ α₁ l) * g * ∏ l ∈ Jᶜ, t l ^ α₁ l) * h1

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
