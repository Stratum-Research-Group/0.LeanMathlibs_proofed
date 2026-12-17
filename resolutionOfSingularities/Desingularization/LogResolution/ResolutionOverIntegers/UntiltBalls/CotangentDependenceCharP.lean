import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives

open IsLocalRing

variable {N c : ℕ} (F : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) [z.IsPrime]

theorem not_indepAt_of_sum_mul_mem_sq (a : Fin c → IntMvPolynomial N) (j0 : Fin c) (hj0 : a j0 ∉ z)
    (hq : ∑ j, a j * F j ∈ z ^ 2) : ¬ IsCotangentLinearIndependent F z := by
  classical
  rintro ⟨h, hli⟩
  set B := Localization.AtPrime z
  rw [Fintype.linearIndependent_iff] at hli
  have hsm : ∀ (b : B) (x : maximalIdeal B),
      algebraMap B (ResidueField B) b • (maximalIdeal B).toCotangent x =
      (maximalIdeal B).toCotangent (b • x) := by
    intro b x
    rw [map_smul, algebraMap_smul]
  have h0 := hli (fun j => algebraMap B (ResidueField B) (algebraMap _ B (a j))) (by
    rw [Finset.sum_congr rfl (fun j _ => hsm _ _), ← map_sum, Ideal.toCotangent_eq_zero]
    have : ((∑ j, algebraMap _ B (a j) • (⟨_, h j⟩ : maximalIdeal B) : maximalIdeal B) : B) =
        algebraMap _ B (∑ j, a j * F j) := by
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, map_sum, map_mul]
      rfl
    rw [this, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hq) j0
  rw [ResidueField.algebraMap_eq, residue_eq_zero_iff] at h0
  exact hj0 ((IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mp h0)

theorem exists_sum_mul_mem_sq_of_not_indepAt (hF : ∀ j, F j ∈ z) (hn : ¬ IsCotangentLinearIndependent F z) :
    ∃ a : Fin c → IntMvPolynomial N, (∃ j, a j ∉ z) ∧ ∑ j, a j * F j ∈ z ^ 2 := by
  classical
  set B := Localization.AtPrime z
  have hr : ∀ j, algebraMap _ B (F j) ∈ maximalIdeal B := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mpr (hF j)
  have hn' : ¬ LinearIndependent (ResidueField B)
      (fun j => (maximalIdeal B).toCotangent ⟨_, hr j⟩) := fun h => hn ⟨hr, h⟩
  rw [Fintype.not_linearIndependent_iff] at hn'
  obtain ⟨g, hg, i0, hi0⟩ := hn'
  choose b hb using fun j => IsLocalRing.residue_surjective (R := B) (g j)
  obtain ⟨⟨s, hs⟩, hint⟩ := IsLocalization.exist_integer_multiples z.primeCompl Finset.univ b
  choose a ha using fun j => hint j (Finset.mem_univ j)
  let y : maximalIdeal B := ∑ j, b j • (⟨_, hr j⟩ : maximalIdeal B)
  have hy0 : (maximalIdeal B).toCotangent y = 0 := by
    rw [← hg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hb j, ← ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at hy0
  have hy : (y : B) = ∑ j, b j * algebraMap _ B (F j) := by
    simp [y, smul_eq_mul]
  have hsum : algebraMap _ B (∑ j, a j * F j) ∈ (z ^ 2).map (algebraMap _ B) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have : algebraMap _ B (∑ j, a j * F j) = algebraMap _ B s * (y : B) := by
      rw [hy, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ha j, Algebra.smul_def, mul_assoc]
    rw [this]
    exact Ideal.mul_mem_left _ _ hy0
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff z.primeCompl] at hsum
  obtain ⟨t, ht, htz⟩ := hsum
  refine ⟨fun j => t * a j, ⟨i0, ?_⟩, ?_⟩
  · intro hmem
    have hai : a i0 ∈ z := ((Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left ht)
    have h2 : algebraMap _ B (a i0) ∈ maximalIdeal B :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mpr hai
    rw [ha i0, Algebra.smul_def] at h2
    have h3 := (Ideal.unit_mul_mem_iff_mem _
      (IsLocalization.map_units B (⟨s, hs⟩ : z.primeCompl))).mp h2
    apply hi0
    rw [← hb i0, IsLocalRing.residue_eq_zero_iff]
    exact h3
  · simpa [Finset.mul_sum, mul_assoc] using htz

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DerivationPartialDerivatives
