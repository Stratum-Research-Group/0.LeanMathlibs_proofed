import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PolynomialComplementEquiv
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.AffineBlowupTowerLocal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity
open IsLocalRing MvPolynomial
universe u

section
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

theorem prefixIdeal_ringEquiv_eq_map (A : Subalgebra k K) {P : Type*} [CommRing P] (E : P ≃+* A) (x : P) (g : ℕ → P) (n : ℕ) :
    BlowupRegularSequence.prefixIdeal A (E x) (fun n => E (g n)) n = (Ideal.span (insert x (g '' Set.Iio n))).map (E : P →+* A) := by
  rw [BlowupRegularSequence.prefixIdeal, Ideal.map_span, Set.image_insert_eq, Set.image_image]; rfl

theorem isRegularSequence_of_ringEquiv (A : Subalgebra k K) {P : Type*} [CommRing P] (E : P ≃+* A) (x : P) (g : ℕ → P) (r : ℕ)
    (hx : ((E x : A) : K) ≠ 0)
    (h : ∀ n < r, ∀ c : P, g n * c ∈ Ideal.span (insert x (g '' Set.Iio n)) →
      c ∈ Ideal.span (insert x (g '' Set.Iio n))) :
    BlowupRegularSequence.IsRegularSequence A (E x) (fun n => E (g n)) r := by
  refine ⟨hx, fun n hn c hc => ?_⟩
  obtain ⟨c, rfl⟩ := E.surjective c
  have hc' : E (g n * c) ∈ (Ideal.span (insert x (g '' Set.Iio n))).map (E : P →+* A) := by
    rw [map_mul, ← prefixIdeal_ringEquiv_eq_map]; exact hc
  rw [ringEquiv_apply_mem_map_iff] at hc'
  rw [prefixIdeal_ringEquiv_eq_map, ringEquiv_apply_mem_map_iff]; exact h n hn c hc'

theorem isRegularRing_quotient_prefixIdeal_of_ringEquiv (A : Subalgebra k K) {P : Type*} [CommRing P] (E : P ≃+* A) (x : P) (g : ℕ → P) (r : ℕ)
    (h : IsRegularRing (P ⧸ Ideal.span (insert x (g '' Set.Iio r)))) :
    IsRegularRing (A ⧸ BlowupRegularSequence.prefixIdeal A (E x) (fun n => E (g n)) r) := by
  rw [prefixIdeal_ringEquiv_eq_map]
  exact IsRegularRing.of_ringEquiv (Ideal.quotientEquiv _ _ E rfl)
end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} {N : ℕ}

theorem span_insert_X_image_C (j : Fin N) (S : Set Λ) :
    Ideal.span (insert (X j : MvPolynomial (Fin N) Λ) (C '' S)) = (Ideal.span S).map C ⊔ Ideal.span {X j} := by
  rw [Ideal.span_insert, Ideal.map_span, sup_comm]

noncomputable def variableChartGenerators (p : ℕ) (t : Fin m → Λ) (N : ℕ) : ℕ → MvPolynomial (Fin N) Λ := fun n =>
  if h : n < m + 1 then C (primeAndParameters p t ⟨n, h⟩) else 0

def indicesBelow (m n : ℕ) : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => k.val < n)

theorem variableChartGenerators_image_Iio {n : ℕ} (hn : n ≤ m + 1) :
    variableChartGenerators p t N '' Set.Iio n = C '' (primeAndParameters p t '' (indicesBelow m n : Set (Fin (m + 1)))) := by
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl' : l < m + 1 := lt_of_lt_of_le hl hn
    refine ⟨primeAndParameters p t ⟨l, hl'⟩, ⟨⟨l, hl'⟩, by simpa [indicesBelow] using hl, rfl⟩, ?_⟩
    simp [variableChartGenerators, hl']
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨k.val, by simpa [indicesBelow] using hk, ?_⟩
    simp [variableChartGenerators, k.isLt]

theorem indicesBelow_eq_univ : indicesBelow m (m + 1) = Finset.univ := by
  ext k; simp only [indicesBelow, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact k.isLt

theorem notMem_indicesBelow {n : ℕ} (h : n < m + 1) : (⟨n, h⟩ : Fin (m + 1)) ∉ indicesBelow m n := by
  simp [indicesBelow]

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} {N : ℕ}

theorem isRegularRing_quotient_maximalIdeal : IsRegularRing (Λ ⧸ maximalIdeal Λ) := by
  letI : Field (Λ ⧸ maximalIdeal Λ) := Ideal.Quotient.field _
  infer_instance

theorem maximalIdeal_eq_span_primeAndParameters (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    maximalIdeal Λ = Ideal.span (primeAndParameters p t '' ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1)))) := by
  rw [primeAndParameters_image_univ, hB.maxl]

theorem mem_span_variableChartGenerators_of_mul_mem (hB : FrobeniusLiftBase Λ p κ red s t φ) (j : Fin N) : ∀ n < m + 1, ∀ c : MvPolynomial (Fin N) Λ,
    variableChartGenerators p t N n * c ∈ Ideal.span (insert (X j) (variableChartGenerators p t N '' Set.Iio n)) →
      c ∈ Ideal.span (insert (X j) (variableChartGenerators p t N '' Set.Iio n)) := by
  intro n hn c hc
  rw [variableChartGenerators_image_Iio hn.le, span_insert_X_image_C] at hc ⊢
  have h1 : variableChartGenerators p t N n = C (primeAndParameters p t ⟨n, hn⟩) := by simp [variableChartGenerators, hn]
  rw [h1] at hc
  exact mem_map_C_sup_span_X_of_C_mul_mem j _ (fun d hd => mem_span_primeAndParameters_of_mul_mem hB _ (notMem_indicesBelow hn) d hd) c hc

theorem span_variableChartGenerators_eq (hB : FrobeniusLiftBase Λ p κ red s t φ) (j : Fin N) :
    Ideal.span (insert (X j) (variableChartGenerators p t N '' Set.Iio (m + 1))) = (maximalIdeal Λ).map C ⊔ Ideal.span {X j} := by
  rw [variableChartGenerators_image_Iio le_rfl, span_insert_X_image_C, indicesBelow_eq_univ, ← maximalIdeal_eq_span_primeAndParameters hB]

theorem isRegularRing_quotient_span_variableChartGenerators (hB : FrobeniusLiftBase Λ p κ red s t φ) (j : Fin N) :
    IsRegularRing (MvPolynomial (Fin N) Λ ⧸ Ideal.span (insert (X j) (variableChartGenerators p t N '' Set.Iio (m + 1)))) := by
  rw [span_variableChartGenerators_eq hB j]
  have := isRegularRing_quotient_maximalIdeal (Λ := Λ)
  exact isRegularRing_quotient_map_C_sup_span_X j (maximalIdeal Λ)

noncomputable def parameterChartGenerators (p : ℕ) (t : Fin m → Λ) (j : Fin N) (i : Fin (m + 1)) : ℕ → MvPolynomial (Fin N) Λ := fun n =>
  if h : n < m then C (primeAndParameters p t (i.succAbove ⟨n, h⟩)) else X j

def insertSuccAboveIndicesBelow (i : Fin (m + 1)) (n : ℕ) : Finset (Fin (m + 1)) :=
  insert i ((Finset.univ.filter (fun l : Fin m => l.val < n)).image i.succAbove)

theorem insert_parameterChartGenerators_image_Iio (j : Fin N) (i : Fin (m + 1)) {n : ℕ} (hn : n ≤ m) :
    insert (C (primeAndParameters p t i)) (parameterChartGenerators p t j i '' Set.Iio n) = C '' (primeAndParameters p t '' (insertSuccAboveIndicesBelow i n : Set (Fin (m + 1)))) := by
  ext z
  constructor
  · rintro (rfl | ⟨l, hl, rfl⟩)
    · exact ⟨primeAndParameters p t i, ⟨i, by simp [insertSuccAboveIndicesBelow], rfl⟩, rfl⟩
    · have hl' : l < m := lt_of_lt_of_le hl hn
      refine ⟨primeAndParameters p t (i.succAbove ⟨l, hl'⟩), ⟨i.succAbove ⟨l, hl'⟩, ?_, rfl⟩, by simp [parameterChartGenerators, hl']⟩
      simp only [insertSuccAboveIndicesBelow, Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Set.mem_insert_iff, Set.mem_image]
      exact Or.inr ⟨⟨l, hl'⟩, by simpa using hl, rfl⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    simp only [insertSuccAboveIndicesBelow, Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Set.mem_insert_iff, Set.mem_image] at hk
    rcases hk with rfl | ⟨a, ha, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨a.val, by simpa using ha, ?_⟩
      simp [parameterChartGenerators, a.isLt]

theorem insertSuccAboveIndicesBelow_eq_univ (i : Fin (m + 1)) : insertSuccAboveIndicesBelow i m = Finset.univ := by
  ext k
  simp only [Finset.mem_univ, iff_true, insertSuccAboveIndicesBelow, Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨a, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, ⟨trivial, a.isLt⟩, h.symm⟩

theorem succAbove_notMem_insertSuccAboveIndicesBelow (i : Fin (m + 1)) {n : ℕ} (h : n < m) : i.succAbove ⟨n, h⟩ ∉ insertSuccAboveIndicesBelow i n := by
  simp only [insertSuccAboveIndicesBelow, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, not_or, not_exists, not_and]
  refine ⟨Fin.succAbove_ne i _, fun a ha he => ?_⟩
  have := Fin.succAbove_right_injective he
  subst this; exact lt_irrefl _ ha.2

theorem mem_span_parameterChartGenerators_of_mul_mem (hB : FrobeniusLiftBase Λ p κ red s t φ) (j : Fin N) (i : Fin (m + 1)) : ∀ n < m + 1, ∀ c : MvPolynomial (Fin N) Λ,
    parameterChartGenerators p t j i n * c ∈ Ideal.span (insert (C (primeAndParameters p t i)) (parameterChartGenerators p t j i '' Set.Iio n)) →
      c ∈ Ideal.span (insert (C (primeAndParameters p t i)) (parameterChartGenerators p t j i '' Set.Iio n)) := by
  intro n hn c hc
  rcases Nat.lt_or_ge n m with h | h
  · rw [insert_parameterChartGenerators_image_Iio j i h.le, ← Ideal.map_span] at hc ⊢
    have h1 : parameterChartGenerators p t j i n = C (primeAndParameters p t (i.succAbove ⟨n, h⟩)) := by simp [parameterChartGenerators, h]
    rw [h1] at hc
    exact mem_map_C_of_C_mul_mem _ (fun d hd => mem_span_primeAndParameters_of_mul_mem hB _ (succAbove_notMem_insertSuccAboveIndicesBelow i h) d hd) c hc
  · have hnm : n = m := by omega
    subst hnm
    rw [insert_parameterChartGenerators_image_Iio j i le_rfl, ← Ideal.map_span] at hc ⊢
    have h1 : parameterChartGenerators p t j i n = X j := by simp [parameterChartGenerators]
    rw [h1] at hc
    exact mem_map_C_of_X_mul_mem _ j c hc

theorem span_parameterChartGenerators_eq (hB : FrobeniusLiftBase Λ p κ red s t φ) (j : Fin N) (i : Fin (m + 1)) :
    Ideal.span (insert (C (primeAndParameters p t i)) (parameterChartGenerators p t j i '' Set.Iio (m + 1))) = (maximalIdeal Λ).map C ⊔ Ideal.span {X j} := by
  have hI : Set.Iio (m + 1) = insert m (Set.Iio m) := by ext l; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega
  have h1 : parameterChartGenerators p t j i m = X j := by simp [parameterChartGenerators]
  rw [hI, Set.image_insert_eq, h1, Set.insert_comm, insert_parameterChartGenerators_image_Iio j i le_rfl, insertSuccAboveIndicesBelow_eq_univ, span_insert_X_image_C, ← maximalIdeal_eq_span_primeAndParameters hB]

theorem isRegularRing_quotient_span_parameterChartGenerators (hB : FrobeniusLiftBase Λ p κ red s t φ) (j : Fin N) (i : Fin (m + 1)) :
    IsRegularRing (MvPolynomial (Fin N) Λ ⧸ Ideal.span (insert (C (primeAndParameters p t i)) (parameterChartGenerators p t j i '' Set.Iio (m + 1)))) := by
  rw [span_parameterChartGenerators_eq hB j i]
  have := isRegularRing_quotient_maximalIdeal (Λ := Λ)
  exact isRegularRing_quotient_map_C_sup_span_X j (maximalIdeal Λ)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity
