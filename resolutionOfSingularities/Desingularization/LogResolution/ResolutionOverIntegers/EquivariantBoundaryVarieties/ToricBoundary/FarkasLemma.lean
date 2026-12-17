import Desingularization.LogResolution.LogChartAlgebra.LinearExtension
import Desingularization.CommutativeAlgebra.FarkasWeyl
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality

def dotProductHom {n : ℕ} (y : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun x := ∑ j, y j * x j
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]

lemma dotProductHom_apply {n : ℕ} (y x : Fin n → ℤ) : dotProductHom y x = ∑ j, y j * x j := rfl

lemma dotProductHom_comm {n : ℕ} (y x : Fin n → ℤ) : dotProductHom y x = dotProductHom x y := by
  simp only [dotProductHom_apply, mul_comm]

lemma dotProductHom_add_left {n : ℕ} (y y' x : Fin n → ℤ) : dotProductHom (y + y') x = dotProductHom y x + dotProductHom y' x := by
  simp [dotProductHom_apply, add_mul, Finset.sum_add_distrib]

lemma dotProductHom_nsmul_left {n : ℕ} (N : ℕ) (y x : Fin n → ℤ) : dotProductHom (N • y) x = N * dotProductHom y x := by
  simp [dotProductHom_apply, Finset.mul_sum, mul_assoc]

lemma dotProductHom_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (Y : ι → Fin n → ℤ) (x : Fin n → ℤ) :
    dotProductHom (∑ i ∈ s, Y i) x = ∑ i ∈ s, dotProductHom (Y i) x := by
  simp [dotProductHom_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma dotProductHom_single {n : ℕ} (x : Fin n → ℤ) (j : Fin n) : dotProductHom x (Pi.single j 1) = x j := by
  rw [dotProductHom_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem farkas_alternative {n M : ℕ} (a : Fin M → Fin n → ℤ) (v : Fin n → ℤ) :
    (∃ y : Fin n → ℤ, (∀ i, 0 ≤ dotProductHom y (a i)) ∧ dotProductHom y v < 0) ∨
    ∃ D : ℕ, 0 < D ∧ ∃ z : Fin M → ℕ, D • v = ∑ i, z i • a i := by
  by_cases h : ∃ y : Fin n → ℤ, (∀ i, 0 ≤ dotProductHom y (a i)) ∧ dotProductHom y v < 0
  · exact Or.inl h
  right
  simp only [not_exists, not_and, not_lt] at h
  obtain ⟨c, hc0, hc⟩ := Desingularization.LogResolution.BirationalAlgebra.ToricFans.StarSubdivision.exists_nonneg_coeffs_of_farkasLemma Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma (fun i => dotProductHom (a i))
    ((Int.castAddHom ℚ).comp (dotProductHom v)) (by
      intro y hy
      have := h y (fun i => by rw [dotProductHom_comm]; exact hy i)
      rw [dotProductHom_comm] at this
      simpa using this)
  have hv : ∀ j, (v j : ℚ) = ∑ i, c i * (a i j : ℚ) := by
    intro j
    have := hc (Pi.single j 1)
    simpa [dotProductHom_single] using this
  obtain ⟨d, hd, z, hz⟩ := Desingularization.LogResolution.BirationalAlgebra.ToricFans.StarSubdivision.exists_pos_intCast_eq_mul c
  have hz0 : ∀ i, 0 ≤ z i := by
    intro i
    have : (0:ℚ) ≤ z i := by rw [hz]; exact mul_nonneg (by positivity) (hc0 i)
    exact_mod_cast this
  refine ⟨d, hd, fun i => (z i).toNat, ?_⟩
  ext j
  have hq : ((d * v j : ℤ) : ℚ) = ((∑ i, ((z i).toNat : ℤ) * a i j : ℤ) : ℚ) := by
    push_cast
    simp only [hv j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ((z i).toNat : ℚ) = z i := by exact_mod_cast Int.toNat_of_nonneg (hz0 i)
    rw [e, hz]; ring
  have h2 : (d * v j : ℤ) = ∑ i, ((z i).toNat : ℤ) * a i j := by exact_mod_cast hq
  simpa [Finset.sum_apply] using h2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FarkasDuality
