import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_isCentredShrunk {R A O : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) (hcs : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e) (heA : ∀ i, (e i : K) ∈ A)
    (hOA : O ∈ spec A) (hval : IsValuationSubalgebra O) [IsNoetherianRing O] {j : Fin r} (hjO : (e j : K) ∈ nonUnitsIn O) : R ≤ O := by
  have hle : ∀ R₂ ∈ spec A, A ≤ R₂ := fun R₂ h => le_of_mem_spec h
  obtain ⟨η, -, hOη, hRη, hjη⟩ := exists_mem_spec_ge_of_mem_nonUnitsIn hQ hcs heA hle hOA hjO
  exact hRη.trans (le_of_le_of_mem_nonUnitsIn hval hOη (Units.ne_zero _) hjO hjη)

theorem exists_chartUnits_mem_nonUnitsIn {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {A O : Subalgebra k K} {r : ℕ}
    {e : Fin r → Kˣ} {α β : Fin r → ℤ} (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) (hβ : ∀ i, 0 ≤ β i)
    (hOA : O ∈ spec A)
    (hOD : O ∈ ⋃ i, D i) (hloc : IsLocalSubalgebra O) (he : ∀ i, (e i : K) ∈ O) (hπO : π O ⊆ O) :
    ∃ j, (e j : K) ∈ nonUnitsIn O := by
  have hsub : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D O ⊆ nonUnitsIn O := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    apply spanIn_subset_nonUnitsIn (le_refl O) hloc
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hb' : b ∈ O ∧ ∀ O' ∈ ⋃ i, D i, O ≤ O' → b ∈ nonUnitsIn O' := hb
    exact mul_mem_nonUnitsIn (hπO ha) (hb'.2 O hOD le_rfl)
  have hβO : unitMonomial e β ∈ O := unitMonomial_mem_of_nonneg he hβ
  have hmem : unitMonomial e β ∈ radicalIn O {unitMonomial e β} :=
    ⟨hβO, 1, by rw [pow_one]; exact mem_spanIn_singleton_iff.2 ⟨1, O.one_mem, by ring⟩⟩
  rw [← (hbd O hOA).2] at hmem
  obtain ⟨-, n, hn⟩ := hmem
  have hN : unitMonomial e β ∈ nonUnitsIn O := mem_nonUnitsIn_of_pow_mem hβO (spanIn_subset_nonUnitsIn (le_refl O) hloc hsub hn)
  rw [unitMonomial_eq_prod_pow_toNat e hβ] at hN
  obtain ⟨i, -, hi⟩ := exists_mem_nonUnitsIn_of_prod_mem Finset.univ _ (fun i _ => O.pow_mem (he i) _) hN
  exact ⟨i, mem_nonUnitsIn_of_pow_mem (he i) hi⟩

theorem exponent_eq_zero_of_one_mem_ideal {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {A O : Subalgebra k K} {r : ℕ}
    {e : Fin r → Kˣ} {α β : Fin r → ℤ} (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β) (hα : ∀ i, 0 ≤ α i)
    (hOA : O ∈ spec A)
    (h1 : (1 : K) ∈ π O) (he : ∀ i, (e i : K) ∈ O) {j : Fin r} (hjO : (e j : K) ∈ nonUnitsIn O) : α j = 0 := by
  by_contra hne
  have hN := unitMonomial_mem_nonUnitsIn he hjO hα hne
  rw [(hbd O hOA).1] at h1
  obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton_iff.1 h1
  have hu : IsUnitIn O (c * unitMonomial e α) := by
    rw [← e1]; exact ⟨O.one_mem, one_ne_zero, by rw [inv_one]; exact O.one_mem⟩
  exact hN.2 (isUnitIn_of_isUnitIn_mul hc hN.1 hu)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
