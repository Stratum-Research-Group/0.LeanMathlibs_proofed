import Desingularization.SemistableReduction.CubeCharts.LogCoordinatesOfAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {σ : Type}

theorem hasCoeffsIn_one (S : Subalgebra k K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_mul {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem mapsToUnitMultiple_mul {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m m' : K} (h : MapsToUnitMultiple (S : Set K) τ m)
    (h' : MapsToUnitMultiple (S : Set K) τ m') : MapsToUnitMultiple (S : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu1', hτ'⟩ := h'
  refine ⟨u * u', hasCoeffsIn_mul hu hu', by simp [hu1, hu1'], ?_⟩
  rw [map_mul, hτ, hτ', map_mul]
  ring

theorem mapsToUnitMultiple_inv (hA : CoeffSpanProperties k) {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K} (hm : m ≠ 0)
    (h : MapsToUnitMultiple (S : Set K) τ m) : MapsToUnitMultiple (S : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : Desingularization.LogRegularModels.IsUnitIn S (constantCoeff u) := by
    rw [hu1]
    exact ⟨S.one_mem, one_ne_zero, by simpa using S.one_mem⟩
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv (R := S) hu hU
  refine ⟨u⁻¹, hinv, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_inv, hu1, inv_one]
  · have h1 : τ m⁻¹ * τ m = 1 := by rw [← map_mul, inv_mul_cancel₀ hm, map_one]
    rw [hτ] at h1
    have hone : (C m * u) * (C m⁻¹ * u⁻¹) = 1 := by
      calc (C m * u) * (C m⁻¹ * u⁻¹) = C (m * m⁻¹) * (u * u⁻¹) := by rw [map_mul]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hm, hmul, map_one, one_mul]
    calc τ m⁻¹ = τ m⁻¹ * ((C m * u) * (C m⁻¹ * u⁻¹)) := by rw [hone, mul_one]
      _ = (τ m⁻¹ * (C m * u)) * (C m⁻¹ * u⁻¹) := by ring
      _ = C m⁻¹ * u⁻¹ := by rw [h1, one_mul]

theorem mapsToUnitMultiple_zpow (hA : CoeffSpanProperties k) {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K} (hm : m ≠ 0)
    (h : MapsToUnitMultiple (S : Set K) τ m) (n : ℤ) : MapsToUnitMultiple (S : Set K) τ (m ^ n) := by
  have hn : ∀ n : ℕ, MapsToUnitMultiple (S : Set K) τ (m ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨1, hasCoeffsIn_one S, by simp, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact mapsToUnitMultiple_mul ih h
  rcases n with n | n
  · simpa using hn n
  · rw [zpow_negSucc]
    exact mapsToUnitMultiple_inv hA (pow_ne_zero _ hm) (hn _)

theorem mapsToUnitMultiple_prod (hA : CoeffSpanProperties k) {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, MapsToUnitMultiple (S : Set K) τ (f i)) : MapsToUnitMultiple (S : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, hasCoeffsIn_one S, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mapsToUnitMultiple_mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mapsToUnitMultiple_of_eq_C {S : Subalgebra k K} {τ : SeriesAlgHom k K σ} {m : K} (h : τ m = C m) : MapsToUnitMultiple (S : Set K) τ m :=
  ⟨1, hasCoeffsIn_one S, by simp, by rw [h, mul_one]⟩

theorem mapsToUnitMultiple_of_eq_C_mul_one_add_X (S : Subalgebra k K) {τ : SeriesAlgHom k K Unit} {m : K} (h : τ m = C m * (1 + X ())) :
    MapsToUnitMultiple (S : Set K) τ m := by
  classical
  refine ⟨1 + X (), fun d => ?_, by simp, h⟩
  rw [map_add, coeff_one, coeff_X]
  split_ifs <;> simp [S.one_mem, S.zero_mem, add_mem]

theorem mapsToUnitMultiple_of_bot {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K}
    (h : MapsToUnitMultiple ((⊥ : Subalgebra k K) : Set K) τ m) : MapsToUnitMultiple (S : Set K) τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => (bot_le : (⊥ : Subalgebra k K) ≤ S) (hu d), hu1, hτ⟩
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
