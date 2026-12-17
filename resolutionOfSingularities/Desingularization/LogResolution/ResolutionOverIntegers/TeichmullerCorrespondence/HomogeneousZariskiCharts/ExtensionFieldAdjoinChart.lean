import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.FiniteGenerationNormalCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.MixedLaurentExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalTriviality
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem exists_mem_spec_dominated_of_le {AA R : Subalgebra Λ K} (hL : IsLocalSubalgebra R) (hle : AA ≤ R) :
    ∃ R'' ∈ spec AA, R'' ≤ R ∧ nonUnitsIn R'' ⊆ nonUnitsIn R ∧ ∀ b ∈ AA, IsUnitIn R b → b⁻¹ ∈ R'' := by
  have := isLocalRing_of_isLocalSubalgebra hL
  let p : Ideal AA := (IsLocalRing.maximalIdeal R).comap (Subalgebra.inclusion hle)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hmem : ∀ d : AA, d ∉ p ↔ IsUnitIn R (d : K) := by
    intro d
    have e := isUnitIn_coe_iff (Subalgebra.inclusion hle d)
    change IsUnitIn R (d : K) ↔ _ at e
    rw [e]
    show ¬ (Subalgebra.inclusion hle d ∈ IsLocalRing.maximalIdeal R) ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  have hle2 : localizationAt AA p ≤ R := by
    refine Algebra.adjoin_le (Set.union_subset hle ?_)
    rintro _ ⟨b, hb, rfl⟩
    exact ((hmem b).1 hb).2.2
  refine ⟨localizationAt AA p, ⟨p, hp, rfl⟩, hle2, ?_,
    fun b hb hu => inv_mem_localizationAt (b := ⟨b, hb⟩) ((hmem ⟨b, hb⟩).2 hu)⟩
  rintro y ⟨hy, hyn⟩
  refine ⟨hle2 hy, fun hu => hyn ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hy
  have hbu := (hmem b).1 hb
  have hau : IsUnitIn R (a : K) := by
    have e : (a : K) = (a : K) / b * b := by rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    rw [e]
    exact isUnitIn_mul hu hbu
  exact isUnitIn_div hp ((hmem a).2 hau) hb
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

theorem dominates_comapBase_of_le {R R'' : Subalgebra Λ K'} (h1 : R'' ≤ R) (h2 : nonUnitsIn R'' ⊆ nonUnitsIn R) :
    Dominates (comapBase (K := K) R) (comapBase (K := K) R'') := by
  refine ⟨fun x hx => h1 hx, ?_⟩
  rintro x ⟨hx, hxn⟩
  refine ⟨h1 hx, fun hu => ?_⟩
  have hn : algebraMap K K' x ∈ nonUnitsIn R'' := ⟨hx, fun hu' => hxn (isUnitIn_comapBase hu')⟩
  apply (h2 hn).2
  exact ⟨hu.1, (map_ne_zero _).2 hu.2.1, by rw [← map_inv₀]; exact hu.2.2⟩

theorem spec_adjoin_mapToExtensionField {X : PointSpace Λ K} (hX : IsNormalVariety X) {AA : Subalgebra Λ K'} {A : Subalgebra Λ K} (hAX : spec A ⊆ X)
    (hdn : ∀ R' ∈ spec AA, ∃ R ∈ X, Dominates (comapBase R') R) :
    spec (Algebra.adjoin Λ ((AA : Set K') ∪ (mapToExtensionField (K' := K') A : Set K'))) =
      {R | R ∈ spec AA ∧ ∀ a ∈ A, algebraMap K K' a ∈ R} := by
  set P := Algebra.adjoin Λ ((AA : Set K') ∪ (mapToExtensionField (K' := K') A : Set K'))
  have hAAP : AA ≤ P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAP : ∀ a ∈ A, algebraMap K K' a ∈ P := fun a ha =>
    Algebra.subset_adjoin (Or.inr (Subalgebra.mem_map.2 ⟨a, ha, rfl⟩))
  ext R
  constructor
  · intro hR
    obtain ⟨hL, hPR, hfr⟩ := mem_spec_iff_isLocalSubalgebra.1 hR
    obtain ⟨R'', hR'', hle, hnu, hinv⟩ := exists_mem_spec_dominated_of_le hL (hAAP.trans hPR)
    obtain ⟨S₀, hS₀, hdom⟩ := hdn R'' hR''
    have hdomR : Dominates (comapBase (K := K) R) S₀ := dominates_trans (dominates_comapBase_of_le hle hnu) hdom
    have hS₀A : S₀ ∈ spec A := mem_spec_of_dominates hX hAX hS₀ hdomR hR hAP
    have hAR'' : ∀ a ∈ A, algebraMap K K' a ∈ R'' := fun a ha =>
      hdom.1 ((mem_spec_iff_isLocalSubalgebra.1 hS₀A).2.1 ha)
    have hPR'' : P ≤ R'' := by
      refine Algebra.adjoin_le (Set.union_subset (mem_spec_iff_isLocalSubalgebra.1 hR'').2.1 ?_)
      rintro _ hx
      obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hAR'' a ha
    have hRR'' : R ≤ R'' := by
      intro x hx
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hfr x hx
      have hbi : b⁻¹ ∈ R'' := by
        by_contra hc
        have hbn : b ∈ nonUnitsIn R'' := ⟨hPR'' hb, fun hu => hc hu.2.2⟩
        exact (hnu hbn).2 hbu
      rw [div_eq_mul_inv]
      exact R''.mul_mem (hPR'' ha) hbi
    have e : R = R'' := le_antisymm hRR'' hle
    exact ⟨e ▸ hR'', fun a ha => hPR (hAP a ha)⟩
  · rintro ⟨hR, hAR⟩
    have hAAR := (mem_spec_iff_isLocalSubalgebra.1 hR).2.1
    refine mem_spec_of_le_of_le hAAP (Algebra.adjoin_le (Set.union_subset hAAR ?_)) hR
    rintro _ hx
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
    exact hAR a ha

theorem isNormalAffineChart_adjoin_mapToExtensionField [FaithfulSMul Λ K'] {X : PointSpace Λ K} (hX : IsNormalVariety X) {AA : Subalgebra Λ K'} (hAA : IsNormalAffineChart AA) (hv : IsNormalVariety (spec AA))
    {A : Subalgebra Λ K} (hA : A.FG) (hAX : spec A ⊆ X) (hdn : ∀ R' ∈ spec AA, ∃ R ∈ X, Dominates (comapBase R') R) :
    IsNormalAffineChart (Algebra.adjoin Λ ((AA : Set K') ∪ (mapToExtensionField (K' := K') A : Set K'))) := by
  refine isNormalAffineChart_of_fg_of_spec_subset hv ?_ ?_ ?_
  · rw [Algebra.adjoin_union, Algebra.adjoin_eq, Algebra.adjoin_eq]
    exact hAA.1.sup (hA.map _)
  · intro x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hAA.2.1 x
    exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, Algebra.subset_adjoin (Or.inl hb), hb0, e⟩
  · rw [spec_adjoin_mapToExtensionField hX hAX hdn]
    exact fun R hR => hR.1
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RetractingPlaces
