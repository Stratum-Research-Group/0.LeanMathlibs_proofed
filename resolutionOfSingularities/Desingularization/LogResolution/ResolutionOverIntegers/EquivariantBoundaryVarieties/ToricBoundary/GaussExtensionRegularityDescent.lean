import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientKrullDimBound
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent MvPolynomial IsLocalRing
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem exists_nonUnitsIn_eq_spanIn_of_gaussPoint (R : Subalgebra k K) [IsLocalRing R] (hN : IsNoetherianRing R)
    (T : Set K) (T' : Set (RationalFunctionField K j)) (c : ℕ) (y : Fin c → RationalFunctionField K j) (hT : T ⊆ R) (hT' : T' ⊆ gaussPoint (j := j) R)
    (hspan : spanIn (gaussPoint (j := j) R) T' = spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' T))
    (hm : nonUnitsIn (gaussPoint (j := j) R) = spanIn (gaussPoint (j := j) R) (T' ∪ Set.range y))
    (hdim : ringKrullDim (gaussPoint (j := j) R ⧸ Ideal.span {x : gaussPoint (j := j) R | (x : RationalFunctionField K j) ∈ T'}) = (c : WithBot ℕ∞)) :
    ∃ y' : Fin c → K, (∀ i, y' i ∈ R) ∧ nonUnitsIn R = spanIn R (T ∪ Set.range y') ∧
      ringKrullDim (R ⧸ Ideal.span {x : R | (x : K) ∈ T}) = (c : WithBot ℕ∞) := by
  have := isLocalRing_gaussPoint (j := j) R
  set I : Ideal R := Ideal.span {x : R | (x : K) ∈ T} with hIdef
  set I' : Ideal (gaussPoint (j := j) R) := Ideal.span {x : gaussPoint (j := j) R | (x : RationalFunctionField K j) ∈ T'} with hI'def
  let ι := algebraMap K (RationalFunctionField K j)
  have hspS : Submodule.span (gaussPoint (j := j) R) T' = Submodule.span (gaussPoint (j := j) R) (ι '' T) :=
    SetLike.coe_injective hspan
  have hsp : Submodule.span (gaussPoint (j := j) R) T' = Submodule.span (gaussPoint (j := j) R) (ι '' ((↑) '' (I : Set R))) := by
    rw [hspS]
    apply le_antisymm
    · refine Submodule.span_mono (Set.image_mono fun t ht => ⟨⟨t, hT ht⟩, Ideal.subset_span ht, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact algebraMap_mem_spanIn_gaussPoint R ((mem_spanIn_iff_mem_span hT x).2 hx)
  have hm' : nonUnitsIn (gaussPoint (j := j) R) ⊆ spanIn (gaussPoint (j := j) R) (ι '' ((↑) '' (I : Set R)) ∪ Set.range y) := by
    rw [hm]; unfold spanIn
    rw [Submodule.span_union, Submodule.span_union, hsp]
  have hyN : ∀ i, y i ∈ nonUnitsIn (gaussPoint (j := j) R) := fun i => by
    rw [hm]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hle : I ≤ I'.comap (toGaussPoint (j := j) R) := by
    intro x hx
    show toGaussPoint R x ∈ I'
    rw [← mem_spanIn_iff_mem_span hT', coe_toGaussPoint, hspan]
    exact algebraMap_mem_spanIn_gaussPoint R ((mem_spanIn_iff_mem_span hT x).2 hx)
  have hI' : I' ≠ ⊤ := by
    intro h
    have : Subsingleton (gaussPoint (j := j) R ⧸ I') := Ideal.Quotient.subsingleton_iff.2 h
    rw [ringKrullDim_eq_bot_of_subsingleton] at hdim
    exact WithBot.bot_ne_coe hdim
  have hI : I ≠ ⊤ := by
    intro h
    apply hI'
    have h1 : toGaussPoint (j := j) R 1 ∈ I' := hle (by rw [h]; exact Submodule.mem_top)
    rw [map_one] at h1
    exact (Ideal.eq_top_iff_one _).2 h1
  have := hN
  obtain ⟨d, z, hz, hmz, hind⟩ := exists_minimal_generators_maximalIdeal_sup (A := R) I
  have hdc : d ≤ c := le_card_of_nonUnitsIn_gaussPoint_subset_spanIn R I z hz hind y hyN hm'
  let y' : Fin c → K := fun i => if h : (i : ℕ) < d then ((z ⟨i, h⟩ : R) : K) else 0
  have hy'R : ∀ i, y' i ∈ R := fun i => by
    simp only [y']; split_ifs
    · exact (z _).2
    · exact zero_mem _
  have hzy : ∀ i : Fin d, ((z i : R) : K) = y' ⟨i, lt_of_lt_of_le i.2 hdc⟩ := fun i => by
    simp only [y', dif_pos i.2]
  have hmeq : maximalIdeal R = I ⊔ Ideal.span (Set.range z) :=
    le_antisymm hmz (sup_le (IsLocalRing.le_maximalIdeal hI)
      (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz i)))
  refine ⟨y', hy'R, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨hxR, hnu⟩
      have hxm : (⟨x, hxR⟩ : R) ∈ maximalIdeal R := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit]; exact hnu
      rw [hmeq, Submodule.mem_sup] at hxm
      obtain ⟨a, ha, b, hb, e⟩ := hxm
      have hx : x = (a : K) + (b : K) := by rw [← Subalgebra.coe_add, e]
      rw [hx]
      unfold spanIn
      refine add_mem (Submodule.span_mono Set.subset_union_left ((mem_spanIn_iff_mem_span hT a).2 ha)) ?_
      have hX : Set.range y' ⊆ R := by rintro _ ⟨i, rfl⟩; exact hy'R i
      refine Submodule.span_mono Set.subset_union_right ((mem_spanIn_iff_mem_span hX b).2 ?_)
      refine Ideal.span_mono ?_ hb
      rintro _ ⟨i, rfl⟩
      exact ⟨_, (hzy i).symm⟩
    · have hL : IsLocalSubalgebra R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.2 inferInstance
      rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hL]
      unfold spanIn
      refine Submodule.span_mono (Set.union_subset ?_ ?_)
      · intro t ht
        refine ⟨hT ht, fun hu => hI ?_⟩
        have h1 : (⟨t, hT ht⟩ : R) ∈ I := Ideal.subset_span ht
        exact Ideal.eq_top_of_isUnit_mem _ h1 ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit _).1 hu)
      · rintro _ ⟨i, rfl⟩
        by_cases h : (i : ℕ) < d
        · have e : y' i = ((z ⟨i, h⟩ : R) : K) := by simp only [y', dif_pos h]
          rw [e]
          exact ⟨(z _).2, fun hu => (IsLocalRing.mem_maximalIdeal _).1 (hz _) ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_iff_isUnit _).1 hu)⟩
        · have e : y' i = 0 := by simp only [y', dif_neg h]
          rw [e]
          exact ⟨zero_mem _, fun hu => hu.2.1 rfl⟩
  · apply le_antisymm
    · have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
      have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      have hmA : maximalIdeal (R ⧸ I) = Ideal.span (Ideal.Quotient.mk I '' Set.range z) := by
        rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, hmeq, Ideal.map_sup,
          Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span]
      have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)
      have h2 : (maximalIdeal (R ⧸ I)).spanFinrank ≤ c := by
        rw [hmA]
        refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.finite_range z).image _)) ?_
        refine le_trans (Set.ncard_image_le (Set.finite_range z)) (le_trans ?_ hdc)
        classical
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
        exact Finset.card_image_le.trans (by simp)
      refine le_trans h1 ?_
      exact_mod_cast h2
    · rw [← hdim]; exact ringKrullDim_quotient_le_of_le_comap R hN I I' hle hI hI'

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

theorem gaussExtensionRegularityDescent (k : Type u) [CommRing k] : GaussDescent.GaussExtensionRegularityDescent k := by
  intro K _ _ _ j R _ hN T T' c y hT hT' hspan hy hm hdim
  exact GaussPointRegularity.exists_nonUnitsIn_eq_spanIn_of_gaussPoint R hN T T' c y hT hT' hspan hm hdim

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
