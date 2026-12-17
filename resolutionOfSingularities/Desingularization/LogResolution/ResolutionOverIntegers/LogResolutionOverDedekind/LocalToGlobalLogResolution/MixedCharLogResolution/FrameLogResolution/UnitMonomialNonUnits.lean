import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PermutedLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_single_one {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) : unitMonomial e (Pi.single j 1) = (e j : K) := by
  unfold unitMonomial
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_apply, hij]
  · simp

theorem unitMonomial_eq_prod_pow_toNat {r : ℕ} (e : Fin r → Kˣ) {a : Fin r → ℤ} (ha : ∀ i, 0 ≤ a i) :
    unitMonomial e a = ∏ i, (e i : K) ^ (a i).toNat := by
  unfold unitMonomial; rw [Units.coe_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem unitMonomial_mem_nonUnitsIn {R₂ : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} (he : ∀ i, (e i : K) ∈ R₂) {j : Fin r}
    (hj : (e j : K) ∈ nonUnitsIn R₂) {q : Fin r → ℤ} (hq : ∀ i, 0 ≤ q i) (hqj : q j ≠ 0) : unitMonomial e q ∈ nonUnitsIn R₂ := by
  have hd : ∀ i, 0 ≤ (q - Pi.single j (1 : ℤ) : Fin r → ℤ) i := by
    intro i
    by_cases h : i = j
    · subst h; simp only [Pi.sub_apply, Pi.single_eq_same]; have := hq i; omega
    · simp [Pi.single_apply, h, hq i]
  rw [show q = (q - Pi.single j (1 : ℤ)) + Pi.single j 1 by abel, unitMonomial_add_eq_mul, unitMonomial_single_one]
  exact mul_mem_nonUnitsIn (unitMonomial_mem_of_nonneg he hd) hj

theorem exists_mem_spec_ge_of_mem_nonUnitsIn {R A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) (hcs : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e) (heA : ∀ i, (e i : K) ∈ A)
    (hle : ∀ R₂ ∈ spec A, A ≤ R₂) {R₂ : Subalgebra k K} (hR₂ : R₂ ∈ spec A) {j : Fin r}
    (hj : (e j : K) ∈ nonUnitsIn R₂) : ∃ η ∈ spec A, R₂ ≤ η ∧ R ≤ η ∧ (e j : K) ∈ nonUnitsIn η := by
  obtain ⟨η, hη, h1, h2, h3⟩ := hcs.2.2 (Pi.evalAddMonoidHom (fun _ => ℤ) j) (fun q hq => (hQ q).1 hq j)
    ⟨Pi.single j 1, (hQ _).2 (fun i => by by_cases h : i = j <;> simp [Pi.single_apply, h]), by simp⟩ R₂ hR₂ (fun q hq hqj =>
    unitMonomial_mem_nonUnitsIn (fun i => hle R₂ hR₂ (heA i)) hj ((hQ q).1 hq) hqj)
  refine ⟨η, hη, h1, h2, ?_⟩
  have := h3 (Pi.single j 1) ((hQ _).2 (fun i => by by_cases h : i = j <;> simp [Pi.single_apply, h]))
    (by simp)
  rwa [unitMonomial_single_one] at this

end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_of_chartUnits_mem_nonUnitsIn {A R O η : Subalgebra k K} (hRA : R ∈ spec A) (hpt : IsChartPoint R) {πR : Set K} (C : LogCoordinates R πR)
    (hS : IsPositiveOrthant C) (j : Fin C.r) (hOA : O ∈ spec A) (hRO : R ≤ O) (hval : IsValuationSubalgebra O) [IsNoetherianRing O]
    (hjO : (C.e j : K) ∈ nonUnitsIn O) (hηA : η ∈ spec A) (hRη : R ≤ η) (hjη : (C.e j : K) ∈ nonUnitsIn η) : η ≤ O := by
  refine le_of_forall_mem_nonUnitsIn hRO (exists_isUnitIn_mul_mem_of_mem_spec hηA (le_of_mem_spec hRA)) (fun z hz hzO => ?_)
  have hmem := mem_spanIn_singleton_of_mem_nonUnitsIn hRO hval (exists_isUnitIn_mul_mem_of_mem_spec hOA (le_of_mem_spec hRA)) hjO (Units.ne_zero _)
    (isPrimeElementIn_boundaryEquation hpt C hS j) (boundaryEquation_mem_nonUnitsIn hpt C hS j) hz hzO
  obtain ⟨r', hr', rfl⟩ := mem_spanIn_singleton_iff.1 hmem
  exact mul_mem_nonUnitsIn (hRη hr') hjη

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
