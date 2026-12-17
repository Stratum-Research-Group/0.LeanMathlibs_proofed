import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentChartOver
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExtensionFieldAdjoinChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_of_mem_spec_adjoinInverse {C R : Subalgebra Λ K} {h : K} (hh : h ∈ C) (hh0 : h ≠ 0) (hR : R ∈ spec (adjoinInverse C h)) :
    IsUnitIn R h :=
  ⟨(mem_spec_iff_isLocalSubalgebra.1 hR).2.1 (Algebra.subset_adjoin (Or.inl hh)), hh0,
    (mem_spec_iff_isLocalSubalgebra.1 hR).2.1 (Algebra.subset_adjoin (Or.inr rfl))⟩

theorem exists_adjoinInverse_inv_mem {A R₀ : Subalgebra Λ K} (hR₀ : R₀ ∈ spec A) {h₁ u₂ u₃ : K} (hh₁ : h₁ ∈ A) (hh₁0 : h₁ ≠ 0)
    (hR₀h₁ : R₀ ∈ spec (adjoinInverse A h₁)) (hu₂ : u₂ ∈ adjoinInverse A h₁) (hu₂U : IsUnitIn R₀ u₂)
    (hu₃ : u₃ ∈ Algebra.adjoin Λ ((adjoinInverse A h₁ : Set K) ∪ {u₂⁻¹})) (hu₃U : IsUnitIn R₀ u₃) :
    ∃ h ∈ A, h ≠ 0 ∧ R₀ ∈ spec (adjoinInverse A h) ∧ adjoinInverse A h₁ ≤ adjoinInverse A h ∧ u₂⁻¹ ∈ adjoinInverse A h ∧
      u₃⁻¹ ∈ adjoinInverse A h := by
  obtain ⟨a₂, ha₂, n, e₂⟩ := exists_eq_mul_inv_pow_of_mem_adjoin hh₁ hh₁0 hu₂
  obtain ⟨c, hc, k, e₃⟩ := exists_eq_mul_inv_pow_of_mem_adjoin (B := adjoinInverse A h₁) hu₂ hu₂U.2.1 hu₃
  obtain ⟨a₃, ha₃, m, ec⟩ := exists_eq_mul_inv_pow_of_mem_adjoin hh₁ hh₁0 hc
  have hU1 : IsUnitIn R₀ h₁ := isUnitIn_of_mem_spec_adjoinInverse hh₁ hh₁0 hR₀h₁
  have ea₂ : a₂ = u₂ * h₁ ^ n := by
    rw [e₂, mul_assoc, mul_comm (h₁⁻¹ ^ n), pow_mul_inv_pow_eq_one hh₁0, mul_one]
  have ea₃ : a₃ = u₃ * u₂ ^ k * h₁ ^ m := by
    rw [e₃, ec]
    linear_combination (-a₃) * pow_mul_inv_pow_eq_one hh₁0 m + (-(a₃ * h₁ ^ m * h₁⁻¹ ^ m)) * pow_mul_inv_pow_eq_one hu₂U.2.1 k
  have hU2 : IsUnitIn R₀ a₂ := by rw [ea₂]; exact isUnitIn_mul hu₂U (isUnitIn_pow hU1 n)
  have hU3 : IsUnitIn R₀ a₃ := by rw [ea₃]; exact isUnitIn_mul (isUnitIn_mul hu₃U (isUnitIn_pow hu₂U k)) (isUnitIn_pow hU1 m)
  have hA : h₁ * a₂ * a₃ ∈ A := A.mul_mem (A.mul_mem hh₁ ha₂) ha₃
  have hU : IsUnitIn R₀ (h₁ * a₂ * a₃) := isUnitIn_mul (isUnitIn_mul hU1 hU2) hU3
  have h0 := hU.2.1
  have h20 := hU2.2.1
  have h30 := hU3.2.1
  set h := h₁ * a₂ * a₃ with hdef
  have hi : h⁻¹ ∈ adjoinInverse A h := Algebra.subset_adjoin (Or.inr rfl)
  have hA' : ∀ x ∈ A, x ∈ adjoinInverse A h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hi1 : h₁⁻¹ ∈ adjoinInverse A h := by
    have e : h₁⁻¹ = (a₂ * a₃) * h⁻¹ := by rw [hdef]; field_simp
    rw [e]; exact (adjoinInverse A h).mul_mem (hA' _ (A.mul_mem ha₂ ha₃)) hi
  have hi2 : a₂⁻¹ ∈ adjoinInverse A h := by
    have e : a₂⁻¹ = (h₁ * a₃) * h⁻¹ := by rw [hdef]; field_simp
    rw [e]; exact (adjoinInverse A h).mul_mem (hA' _ (A.mul_mem hh₁ ha₃)) hi
  have hi3 : a₃⁻¹ ∈ adjoinInverse A h := by
    have e : a₃⁻¹ = (h₁ * a₂) * h⁻¹ := by rw [hdef]; field_simp
    rw [e]; exact (adjoinInverse A h).mul_mem (hA' _ (A.mul_mem hh₁ ha₂)) hi
  have hle : adjoinInverse A h₁ ≤ adjoinInverse A h :=
    Algebra.adjoin_le (Set.union_subset hA' (Set.singleton_subset_iff.2 hi1))
  have hR₀h : R₀ ∈ spec (adjoinInverse A h) := by
    rw [show adjoinInverse A h = Algebra.adjoin Λ ((A : Set K) ∪ {h⁻¹}) from rfl, spec_adjoin_inv_eq hA h0]
    exact ⟨hR₀, hU.2.2⟩
  refine ⟨h, hA, h0, hR₀h, hle, ?_, ?_⟩
  · have e : u₂⁻¹ = a₂⁻¹ * h₁ ^ n := by rw [e₂, mul_inv, inv_pow, inv_inv]
    rw [e]; exact (adjoinInverse A h).mul_mem hi2 (pow_mem (hA' _ hh₁) n)
  · have e : u₃⁻¹ = a₃⁻¹ * h₁ ^ m * u₂ ^ k := by
      rw [e₃, ec, mul_inv, mul_inv, inv_pow, inv_inv, inv_pow, inv_inv]
    rw [e]
    exact (adjoinInverse A h).mul_mem ((adjoinInverse A h).mul_mem hi3 (pow_mem (hA' _ hh₁) m)) (pow_mem (hle hu₂) k)
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

theorem algebraMap_mem_awayMixedLaurentExtension {C : Subalgebra Λ K} (h : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') {c : K} (hc : c ∈ C) :
    algebraMap K K' c ∈ awayMixedLaurentExtension C h z :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Subalgebra.mem_map.2 ⟨c, Algebra.subset_adjoin (Or.inl hc), rfl⟩)))
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
