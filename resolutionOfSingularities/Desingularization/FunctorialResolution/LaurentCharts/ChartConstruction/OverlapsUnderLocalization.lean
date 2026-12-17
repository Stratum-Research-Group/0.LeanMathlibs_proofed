import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.ChartConstruction
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
namespace Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.OverlapsUnderLocalization
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

private theorem single_mul_monomialInv_zero {h : K} (h0 : h ≠ 0) :
    (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0 = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, neg_zero, add_zero, mul_inv_cancel₀ h0, one_def]

private theorem monomialInv_zero_mem (h : K) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, neg_zero]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra _

private theorem exists_pow_mul_mem_of_adjoin_inv_unit {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {t s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (ht : t ∈ R) (hts : t * s = 1) :
    ∀ y ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s}), ∃ N : ℕ, y * t ^ N ∈ R := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hx⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, by rw [pow_one, mul_comm, hts]; exact R.one_mem⟩
  | algebraMap a => exact ⟨0, by rw [pow_zero, mul_one]; exact R.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : (x + y) * t ^ (N + M) = (x * t ^ N) * t ^ M + (y * t ^ M) * t ^ N := by
      rw [pow_add]; ring
    rw [e]
    exact R.add_mem (R.mul_mem hN (R.pow_mem ht M)) (R.mul_mem hM (R.pow_mem ht N))
  | mul x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨M, hM⟩ := hy
    refine ⟨N + M, ?_⟩
    have e : x * y * t ^ (N + M) = (x * t ^ N) * (y * t ^ M) := by rw [pow_add]; ring
    rw [e]
    exact R.mul_mem hN hM

private theorem goodOverlap_localization {R R' S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {h' : K} (h0 : h' ≠ 0)
    (hm : (single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R') (hRS : R ≤ S) (hov : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap R R') :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.IsDegreeZeroLocalizationOverlap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0) := by
  obtain ⟨t0, ht0, s0, hts, hadj, hs0⟩ := hov
  have ht0R : t0 ∈ R := (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 ht0).1
  have ht0W : t0 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r := (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.1 ht0).2
  have hR'm : (single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0}) := by
    rw [← hadj]; exact Algebra.subset_adjoin (Or.inr hm)
  obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_adjoin_inv_unit ht0R hts _ hR'm
  have hhi : (single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 = 1 := single_mul_monomialInv_zero h0
  have hiS' : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0 := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted; exact Algebra.subset_adjoin (Or.inr rfl)
  have hR'S' : R' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0 := fun x hx => by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted; exact Algebra.subset_adjoin (Or.inl hx)
  have hgW : (single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t0 ^ N ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r :=
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r).mul_mem (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.single_zero_mem_degreeZeroSubalgebra h') ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r).pow_mem ht0W N)
  have hsg : s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 * ((single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t0 ^ N) = s0 := by
    have e : s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 * ((single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t0 ^ N) =
        s0 * (t0 * s0) ^ N * ((single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0) := by ring
    rw [e, hts, hhi, one_pow, mul_one, mul_one]
  have hst : s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 * t0 ^ (N + 1) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 := by
    have e : s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 * t0 ^ (N + 1) =
        (t0 * s0) ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 := by ring
    rw [e, hts, one_pow, one_mul]
  refine ⟨t0 * ((single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t0 ^ N),
    _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨hRS (R.mul_mem ht0R hN), (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r).mul_mem ht0W hgW⟩,
    s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0, ?_, ?_, ?_⟩
  · have e : t0 * ((single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * t0 ^ N) * (s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0) =
        (t0 * s0) ^ (N + 1) * ((single 0 h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0) := by ring
    rw [e, hts, hhi, one_pow, one_mul]
  · apply le_antisymm
    · have hsT : s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 ∈
          Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0}) :=
        Algebra.subset_adjoin (Or.inr rfl)
      have hST : ∀ x ∈ S,
          x ∈ Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0}) :=
        fun x hx => Algebra.subset_adjoin (Or.inl hx)
      have hs0T : s0 ∈ Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0}) := by
        have hx := Subalgebra.mul_mem _ hsT (hST _ (hRS hN)); rwa [hsg] at hx
      have hR0T : Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0}) ≤
          Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0}) := by
        apply Algebra.adjoin_le
        rintro x (hx | hx)
        · exact hST _ (hRS hx)
        · rw [Set.mem_singleton_iff.1 hx]; exact hs0T
      have hiT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0 ∈
          Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0}) := by
        have hx := Subalgebra.mul_mem _ hsT (Subalgebra.pow_mem _ (hST _ (hRS ht0R)) (N + 1))
        rwa [hst] at hx
      have hoT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0 ≤
          Algebra.adjoin k ((S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {s0 ^ (N + 1) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h' 0}) := by
        unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted
        apply Algebra.adjoin_le
        rintro x (hx | hx)
        · apply hR0T; rw [← hadj]; exact Algebra.subset_adjoin (Or.inr hx)
        · rw [Set.mem_singleton_iff.1 hx]; exact hiT
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact hST _ hx
      · exact hoT hx
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · rw [Set.mem_singleton_iff.1 hx]
        refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _)
          (Algebra.subset_adjoin (Or.inr hiS'))
        have h1 : s0 ∈ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ R') := by
          rw [hadj]; exact Algebra.subset_adjoin (Or.inr rfl)
        exact Algebra.adjoin_mono
          (Set.union_subset_union (fun x hx => hRS hx) (fun x hx => hR'S' hx)) h1
  · refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ ?_ _) (Algebra.subset_adjoin (Or.inr
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroPart_iff.2 ⟨hiS', monomialInv_zero_mem h'⟩)))
    exact Algebra.adjoin_mono
      (Set.union_subset_union (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.degreeZeroPart_mono hRS hx)
        (fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.degreeZeroPart_mono hR'S' hx)) hs0

private theorem hasEvenUnits_mono {R S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRS : R ≤ S)
    (hE : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits R) : _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.HasEvenDegreeUnits S :=
  fun m => (hE m).elim fun a ha => ⟨a, ha.1, hRS ha.2.1, hRS ha.2.2⟩

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.localized_overlaps_and_even_units : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.OverlapsLocalize.{u} := by
  intro k K _ _ _ r R R' h h' h0 h'0 hm hm' hov hov' hE hE'
  have hRS : R ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R h 0 := fun x hx => by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted; exact Algebra.subset_adjoin (Or.inl hx)
  have hRS' : R' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R' h' 0 := fun x hx => by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted; exact Algebra.subset_adjoin (Or.inl hx)
  exact ⟨goodOverlap_localization h'0 hm' hRS hov, goodOverlap_localization h0 hm hRS' hov',
    hasEvenUnits_mono hRS hE, hasEvenUnits_mono hRS' hE'⟩

end

end Desingularization.FunctorialResolution.LaurentCharts.ChartConstruction.OverlapsUnderLocalization
