import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.QuasiProjectiveModification
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus

open IsLocalRing

def IndependentInCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R) : Prop :=
  (∀ i, x i ∈ maximalIdeal R) ∧
    ∀ r : Fin k → R, ∑ i, r i * x i ∈ maximalIdeal R ^ 2 → ∀ i, r i ∈ maximalIdeal R

theorem sum_residue_smul_toCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) (r : Fin k → R) :
    ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent ⟨∑ i, r i * x i,
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)⟩ := by
  have h1 : ∀ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent (r i • ⟨x i, hx i⟩) := by
    intro i
    change algebraMap R (ResidueField R) (r i) • _ = _
    rw [algebraMap_smul, map_smul]
  simp_rw [h1, ← map_sum]
  congr 1
  ext
  simp

theorem linearIndependent_toCotangent_iff_independentInCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) ↔
      IndependentInCotangent x := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h
    refine ⟨hx, fun r hr i => ?_⟩
    have := h (fun i => residue R (r i))
      (by rw [sum_residue_smul_toCotangent]; exact (Ideal.toCotangent_eq_zero _ _).mpr hr)
    exact (residue_eq_zero_iff _).mp (this i)
  · rintro ⟨-, h⟩ g hg i
    choose r hr using fun i => residue_surjective (R := R) (g i)
    have hg' : ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ = 0 := by
      simp_rw [hr]; exact hg
    rw [sum_residue_smul_toCotangent, Ideal.toCotangent_eq_zero] at hg'
    rw [← hr i]
    exact (residue_eq_zero_iff _).mpr (h r hg' i)

theorem mem_maximalIdeal_iff_map_mem_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) (b : B) :
    b ∈ maximalIdeal B ↔ φ b ∈ maximalIdeal C := by
  have := IsLocalHom.of_surjective φ hφ
  rw [← Ideal.mem_comap, maximalIdeal_comap]

theorem map_maximalIdeal_sq_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) :
    (maximalIdeal B ^ 2).map φ = maximalIdeal C ^ 2 := by
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective φ hφ]

theorem independentInCotangent_map_ringEquiv {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (e : B ≃+* C) {k : ℕ} (x : Fin k → B) (h : IndependentInCotangent x) : IndependentInCotangent (fun i => e (x i)) := by
  have hφ : Function.Surjective (e : B →+* C) := e.surjective
  refine ⟨fun i => (mem_maximalIdeal_iff_map_mem_of_surjective (e : B →+* C) hφ _).mp (h.1 i), fun r hr i => ?_⟩
  have h2 : e.symm (∑ i, r i * e (x i)) ∈ maximalIdeal B ^ 2 := by
    have := Ideal.mem_map_of_mem (e.symm : C →+* B) hr
    rwa [map_maximalIdeal_sq_of_surjective (e.symm : C →+* B) e.symm.surjective] at this
  have h3 := h.2 (fun i => e.symm (r i)) (by simpa [map_sum, map_mul] using h2) i
  have := (mem_maximalIdeal_iff_map_mem_of_surjective (e : B →+* C) hφ _).mp h3
  simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus
