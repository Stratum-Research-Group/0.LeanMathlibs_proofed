import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.RegularityAtStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ToricResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_iff {R : Subalgebra k K} (T : Set R) (f : K) :
    f ∈ spanIn R (Subtype.val '' T) ↔ ∃ y ∈ Ideal.span T, (y : K) = f := by
  unfold spanIn
  have : (Subtype.val '' T : Set K) = (Algebra.linearMap R K) '' T := rfl
  rw [SetLike.mem_coe, this, Submodule.span_image]
  exact Submodule.mem_map

theorem coe_mem_spanIn_iff {R : Subalgebra k K} (T : Set R) (z : R) :
    (z : K) ∈ spanIn R (Subtype.val '' T) ↔ z ∈ Ideal.span T := by
  rw [mem_spanIn_iff]
  exact ⟨fun ⟨y, hy, e⟩ => Subtype.ext e ▸ hy, fun h => ⟨z, h, rfl⟩⟩

theorem coe_prod_chartUnits_zpow_eq_monomial {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (a : Fin C.r → ℕ) :
    ((∏ i, C.e i ^ ((a i : ℕ) : ℤ) : Kˣ) : K) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation a := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial, LogCoordinates.boundaryEquation, Units.coe_prod]

theorem coe_prod_chartUnits_zpow_single {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (i : Fin C.r) :
    ((∏ j, C.e j ^ (Pi.single i (1 : ℤ) : Fin C.r → ℤ) j : Kˣ) : K) = C.boundaryEquation i := by
  have e : (Pi.single i (1 : ℤ) : Fin C.r → ℤ) = fun j => (((Pi.single i 1 : Fin C.r → ℕ) j : ℕ) : ℤ) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [e, coe_prod_chartUnits_zpow_eq_monomial]
  exact monomial_single C.boundaryEquation i

theorem single_mem_monoid_of_isPositiveOrthant {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) :
    (Pi.single i (1 : ℤ) : Fin C.r → ℤ) ∈ C.Q :=
  (hS _).mpr fun j => by by_cases h : j = i <;> simp [h]

theorem boundaryEquation_mem_of_isPositiveOrthant {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (i : Fin C.r) :
    C.boundaryEquation i ∈ R := by
  have := C.mem _ (single_mem_monoid_of_isPositiveOrthant C hS i)
  rwa [coe_prod_chartUnits_zpow_single] at this

def maximalIdealGenerators {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hx : ∀ i, C.boundaryEquation i ∈ R) : Fin C.r ⊕ Fin C.c → R :=
  Sum.elim (fun i => ⟨C.boundaryEquation i, hx i⟩) (fun j => ⟨C.y j, C.yR j⟩)

theorem monomial_mem {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (a : Fin r → ℕ) :
    monomial x a ∈ R :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _
end

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K]

theorem isLocalRing_of_isChartPoint {R : Subalgebra k K} (h : IsChartPoint R) : IsLocalRing R := LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.1 (LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint h).1
theorem isNoetherianRing_of_isChartPoint {R : Subalgebra k K} (h : IsChartPoint R) : IsNoetherianRing R := (LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint h).2.2.2.1
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem span_maximalIdealGenerators {R : Subalgebra k K} [IsLocalRing R] {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) :
    Ideal.span (Set.range (maximalIdealGenerators C (boundaryEquation_mem_of_isPositiveOrthant C hS))) = maximalIdeal R := by
  set G : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y with hGdef
  have hG : (Submodule.span R G : Submodule R K) =
      Submodule.span R (Subtype.val '' Set.range (maximalIdealGenerators C (boundaryEquation_mem_of_isPositiveOrthant C hS))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra h; push Not at h; exact ha0 (funext h)
        have hnn := (hS a).mp ha
        set b : Fin C.r → ℕ := fun j => (a j).toNat with hb
        have hab : a = fun j => ((b j : ℕ) : ℤ) := funext fun j => (Int.toNat_of_nonneg (hnn j)).symm
        have hbi : b i ≠ 0 := by
          have := hnn i; simp only [hb]; omega
        rw [hab, coe_prod_chartUnits_zpow_eq_monomial, show Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation b = monomial C.boundaryEquation b from rfl, monomial_eq_mul_monomial_sub_single C.boundaryEquation hbi]
        have hm := monomial_mem (boundaryEquation_mem_of_isPositiveOrthant C hS) (b - Pi.single i 1)
        have e : C.boundaryEquation i * monomial C.boundaryEquation (b - Pi.single i 1) =
            (⟨_, hm⟩ : R) • ((maximalIdealGenerators C (boundaryEquation_mem_of_isPositiveOrthant C hS) (Sum.inl i) : R) : K) := by
          rw [Subalgebra.smul_def]; simp [maximalIdealGenerators, mul_comm]
        rw [SetLike.mem_coe, e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨Sum.inl i, rfl⟩, rfl⟩)
      · exact Submodule.subset_span ⟨_, ⟨Sum.inr j, rfl⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i | j, rfl⟩, rfl⟩
      · refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, single_mem_monoid_of_isPositiveOrthant C hS i, ?_, ?_⟩)
        · intro h; simpa using congr_fun h i
        · rw [coe_prod_chartUnits_zpow_single]; rfl
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  ext z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← LocalSubalgebra.isUnitIn_coe_iff]
  have h1 : (z : K) ∈ nonUnitsIn R ↔ ¬ IsUnitIn R z := ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  rw [← h1, C.maxl, spanIn, hG, ← spanIn, coe_mem_spanIn_iff]

theorem maximalIdealGenerators_mem_maximalIdeal {R : Subalgebra k K} [IsLocalRing R] {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C)
    (i : Fin C.r ⊕ Fin C.c) : maximalIdealGenerators C (boundaryEquation_mem_of_isPositiveOrthant C hS) i ∈ maximalIdeal R := by
  rw [← span_maximalIdealGenerators C hS]; exact Ideal.subset_span ⟨i, rfl⟩

end

theorem isRegularLocalRingOfSnc (k : Type u) [CommRing k] [IsNoetherianRing k] : IsRegularLocalRingOfSnc k := by
  intro K _ _ π R hR ⟨C, hS⟩
  have := isLocalRing_of_isChartPoint hR
  have := isNoetherianRing_of_isChartPoint hR
  exact isRegularLocalRing (maximalIdealGenerators C (boundaryEquation_mem_of_isPositiveOrthant C hS)) (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal
