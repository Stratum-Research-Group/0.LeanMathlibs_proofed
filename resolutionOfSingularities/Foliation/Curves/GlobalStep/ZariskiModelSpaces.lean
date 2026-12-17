import Foliation.Curves.GlobalStep.ModelsAndDeltaDivisor
import Foliation.Compat.Algebra.ValuativeBlowupProperties
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem localizationSet_eq_localizationAt {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) :
    localizationSet k A P = (localizationAt A P : Set K) := by
  ext x
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    have h1 : (a : K) ∈ localizationAt A P := le_localizationAt A P a.2
    have h2 : ((b : K))⁻¹ ∈ localizationAt A P := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    rw [div_eq_mul_inv]; exact (localizationAt A P).mul_mem h1 h2
  · intro hx
    obtain ⟨-, h⟩ := Localizations.isLocalizationOf_localizationAt hP
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := h x hx
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, rfl⟩
    intro hbP
    exact (Localizations.mem_iff_not_isUnitIn_localizationAt hP ⟨b, hb⟩).1 hbP hu

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalRingOfModel_iff_mem_spec {s : ℕ} (A : Fin s → Subalgebra k K) (R : Subalgebra k K) :
    IsLocalRingOfModel k A R ↔ ∃ j, R ∈ spec (A j) := by
  constructor
  · rintro ⟨j, P, hP, h⟩
    exact ⟨j, P, hP, SetLike.coe_injective (h.trans (localizationSet_eq_localizationAt hP))⟩
  · rintro ⟨j, P, hP, rfl⟩
    exact ⟨j, P, hP, (localizationSet_eq_localizationAt hP).symm⟩

theorem mem_spaceOfAffineCharts_iff {s : ℕ} (A : Fin s → Subalgebra k K) (R : Subalgebra k K) :
    R ∈ spaceOfAffineCharts A ↔ ∃ j, R ∈ spec (A j) :=
  isLocalRingOfModel_iff_mem_spec A R

theorem isNonunitIn_iff_mem_nonUnits {R : Subalgebra k K} {z : K} (hz : z ∈ R) :
    IsNonunitIn (R : Set K) z ↔ z ∈ nonUnits R := by
  unfold IsNonunitIn nonUnits Desingularization.LogRegularModels.IsUnitIn
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro (h | h)
    · exact ⟨hz, fun h' => h'.2.1 h⟩
    · exact ⟨hz, fun h' => h h'.2.2⟩
  · rintro ⟨-, h⟩
    by_cases h0 : z = 0
    · exact Or.inl h0
    · exact Or.inr fun hi => h ⟨hz, h0, hi⟩

theorem ringDominates_iff_dominates {R S : Subalgebra k K} :
    RingDominates (R : Set K) (S : Set K) ↔ Dominates S R := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ?_⟩
    have hzR : z ∈ R := hz.1
    have hzS : z ∈ S := h1 hzR
    exact (isNonunitIn_iff_mem_nonUnits hzS).1 ((h2 z hzR).1 ((isNonunitIn_iff_mem_nonUnits hzR).2 hz))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (isNonunitIn_iff_mem_nonUnits (h1 hz)).2 (h2 ((isNonunitIn_iff_mem_nonUnits hz).1 h))
    · rcases h with h | h
      · exact Or.inl h
      · by_cases h0 : z = 0
        · exact Or.inl h0
        · exact Or.inr fun hi => h (h1 hi)

def valuationSubringOfSubalgebra (O : Subalgebra k K) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K :=
  { O.toSubring with mem_or_inv_mem' := hO }

def subalgebraOfValuationSubring (V : ValuationSubring K) (hV : IsValuationRingOver k V) : Subalgebra k K :=
  { V.toSubring with algebraMap_mem' := hV }

theorem mem_or_inv_mem_subalgebraOfValuationSubring (V : ValuationSubring K) (hV : IsValuationRingOver k V) :
    ∀ x : K, x ∈ subalgebraOfValuationSubring V hV ∨ x⁻¹ ∈ subalgebraOfValuationSubring V hV :=
  fun x => V.mem_or_inv_mem x

theorem exists_chart_cover_of_isVariety {W : Model k K} (hW : IsNormalVariety W) :
    ∃ (s : ℕ) (A : Fin s → Subalgebra k K), 0 < s ∧ (∀ j, IsAffineChart (A j)) ∧
      ∀ R, IsLocalRingOfModel k A R ↔ R ∈ W := by
  obtain ⟨⟨S, hfin, hne, hch, hWeq⟩, -⟩ := hW
  classical
  let T := hfin.toFinset
  let e := T.equivFin
  refine ⟨T.card, fun i => (e.symm i).1, ?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := hne
    exact Finset.card_pos.2 ⟨B, hfin.mem_toFinset.2 hB⟩
  · intro j
    exact hch _ (hfin.mem_toFinset.1 (e.symm j).2)
  · intro R
    rw [isLocalRingOfModel_iff_mem_spec, hWeq]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨_, hfin.mem_toFinset.1 (e.symm j).2, hj⟩
    · rintro ⟨B, hB, hR⟩
      refine ⟨e ⟨B, hfin.mem_toFinset.2 hB⟩, ?_⟩
      simpa using (show R ∈ spec B from hR)

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem perfectBaseField_of_charZero' (k : Type u) [Field k] [CharZero k] : Desingularization.PerfectBaseField k :=
  @Desingularization.PerfectBaseField.of_perfectField k _ (PerfectField.ofCharZero)

theorem isChart_of_isSmoothModel {s : ℕ} {AX : Fin s → Subalgebra k K} (hM : IsModelData k AX)
    (hs : IsSmoothModel k AX) (j : Fin s) : IsAffineChart (AX j) := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hfg, hfr⟩ := hM.2 j
  refine ⟨hfg, hfr, fun x hx => ?_⟩
  refine hb.mem_local.2 fun R hR => ?_
  have hle : AX j ≤ R := Localizations.le_of_mem_spec hR
  have hRm : IsLocalRingOfModel k AX R := (isLocalRingOfModel_iff_mem_spec AX R).2 ⟨j, hR⟩
  have : IsRegularLocalRing R := hs R hRm
  have : IsIntegrallyClosed R := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing R
  have hfrR : SpansFractionField R := fun z => by
    obtain ⟨a, ha, b, hb', h0, rfl⟩ := hfr z
    exact ⟨a, hle ha, b, hle hb', h0, rfl⟩
  have : IsFractionRing R K := Localizations.isFractionRing_of_spansFractionField hfrR
  have hxR : IsIntegral R x :=
    hb.normal_val.2 fun O hO hRO => hb.normal_val.1 hx O hO (hle.trans hRO)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxR
  rw [← hy]; exact y.2

theorem isVariety_spaceOfAffineCharts {s : ℕ} {AX : Fin s → Subalgebra k K} (hX : IsCompleteModel k AX)
    (hs : IsSmoothModel k AX) : IsNormalVariety (spaceOfAffineCharts AX) := by
  refine ⟨⟨Set.range AX, Set.finite_range _, ⟨AX ⟨0, hX.1.1⟩, Set.mem_range_self _⟩, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨j, rfl⟩; exact isChart_of_isSmoothModel hX.1 hs j
  · ext R
    simp only [mem_spaceOfAffineCharts_iff, Set.mem_iUnion, Set.mem_range, exists_prop]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨AX j, ⟨j, rfl⟩, hj⟩
    · rintro ⟨_, ⟨j, rfl⟩, hj⟩; exact ⟨j, hj⟩
  · intro R hR R' hR' O hO h1 h2
    exact hX.2.1 (valuationSubringOfSubalgebra O hO) (fun c => O.algebraMap_mem c) R R' hR hR'
      (ringDominates_iff_dominates.2 h1) (ringDominates_iff_dominates.2 h2)

end
end Foliation.Curves.GlobalStep
