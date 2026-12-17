import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularParametersRingEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus

theorem independentInCotangent_of_unit_mul_add_mul {A : Type u} [CommRing A] [IsLocalRing A] {n : ℕ} (z z' : Fin n → A) (i₀ : Fin n)
    (η a : Fin n → A) (hη : ∀ i, IsUnit (η i)) (hη₀ : η i₀ = 1) (ha₀ : a i₀ = 0)
    (hz' : ∀ i, z' i = η i * z i + a i * z i₀) (hz : IndependentInCotangent z) : IndependentInCotangent z' := by
  refine ⟨fun i => ?_, fun r hr i => ?_⟩
  · rw [hz' i]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hz.1 i)) (Ideal.mul_mem_left _ _ (hz.1 i₀))
  · classical
    let S : A := ∑ j, r j * a j
    let r' : Fin n → A := fun j => r j * η j + if j = i₀ then S else 0
    have hsum : ∑ j, r j * z' j = ∑ j, r' j * z j := by
      simp only [hz', r', add_mul, Finset.sum_add_distrib, mul_add, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, S, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    have hr' : ∀ j, r' j ∈ maximalIdeal A := hz.2 r' (hsum ▸ hr)
    have hne : ∀ j, j ≠ i₀ → r j ∈ maximalIdeal A := fun j hj => by
      have h1 := hr' j
      simp only [r', if_neg hj, add_zero] at h1
      obtain ⟨v, hv⟩ := hη j
      have e : r j = r j * η j * ↑v⁻¹ := by rw [← hv, mul_assoc, Units.mul_inv, mul_one]
      rw [e]
      exact Ideal.mul_mem_right _ _ h1
    have hS : S - r i₀ * a i₀ ∈ maximalIdeal A := by
      have e : S - r i₀ * a i₀ = ∑ j ∈ Finset.univ.erase i₀, r j * a j := by
        simp only [S]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        ring
      rw [e]
      exact Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ (hne j (Finset.ne_of_mem_erase hj))
    by_cases hi : i = i₀
    · subst hi
      have h1 := hr' i
      simp only [r', if_true, hη₀, mul_one] at h1
      rw [ha₀, mul_zero, sub_zero] at hS
      have e : r i = (r i + S) - S := by ring
      rw [e]
      exact Ideal.sub_mem _ h1 hS
    · exact hne i hi

theorem independentInCotangent_of_isPartOfRegularSystemOfParameters {A : Type u} [CommRing A] [IsLocalRing A] [IsRegularLocalRing A] {m : ℕ}
    (z : Fin m → A) (h : IsPartOfRegularSystemOfParameters A z) : IndependentInCotangent z := by
  obtain ⟨n, t, ht⟩ := h
  have h1 := independentInCotangent_comp_injective _ (independentInCotangent_of_isRegularParameterSystem _ ht) (Fin.castAdd n) (Fin.castAdd_injective m n)
  simpa using h1

theorem isPartOfRegularSystemOfParameters_of_independentInCotangent {A : Type u} [CommRing A] [IsLocalRing A] {m : ℕ} (z : Fin m → A)
    (h : IndependentInCotangent z) : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z :=
  ⟨h.1, (linearIndependent_toCotangent_iff_independentInCotangent z h.1).2 h⟩

theorem spanIn_singleton_mul_unit {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (a : K)
    (w : R) (hw : IsUnit w) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a * (w : K)} = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a} := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  have e : a * (w : K) = w • a := by rw [Algebra.smul_def]; exact mul_comm _ _
  rw [e, Submodule.span_singleton_smul_eq hw]

theorem ne_zero_of_independentInCotangent {A : Type u} [CommRing A] [IsLocalRing A] {n : ℕ} (z : Fin n → A) (hz : IndependentInCotangent z)
    (i : Fin n) : z i ≠ 0 := by
  classical
  intro h0
  have key := hz.2 (fun j => if j = i then 1 else 0) (by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
    exact Ideal.zero_mem _) i
  simp only [if_true] at key
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 key)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses
