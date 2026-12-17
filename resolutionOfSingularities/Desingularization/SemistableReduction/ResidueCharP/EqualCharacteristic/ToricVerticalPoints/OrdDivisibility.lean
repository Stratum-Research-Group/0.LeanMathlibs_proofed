import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.HorizontalMonomials
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundaryComponentValuation
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialGenerators Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata Desingularization.SemistableReduction.LevelIdeals
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem componentsThrough_finite (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hK : KrullDomainProperty vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, (componentsThrough V (pullback X π₀) R).Finite := by
  intro K _ _ X π₀ V h R hR
  have hV := h.2.2.1
  have hπ := isCoherentIdealSheaf_pullback hI hVr h
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, _, hSA, ⟨f, hfS, hf0⟩, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  refine (hK.fin hA (hSA hfS) hf0).subset ?_
  rintro ξ ⟨hξV, hRξ, hc⟩
  have hξA : ξ ∈ spec A := hVr.chart_mem hV hAV hξV (hAR.trans hRξ)
  refine ⟨hξA, isRankOneValuation_of_isBoundaryComponent hB hK ⟨A, hA, hξA⟩ hc, fun hu => ?_⟩
  have hfξ : f ∈ pullback X π₀ ξ := by
    rw [hgen ξ hξA]
    exact subset_span _ _ hfS
  exact (subset_nonunitsIn_of_isBoundaryComponent hc hfξ).2 hu

theorem div_mem_iff_ord_le (hB : SpecLocalizationProperties vk) (hd : IsDiscretelyValued vk) (hI : IdealSheafProperties vk) (hVr : VarietyProperties vk) (hK : KrullDomainProperty vk) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : ModelSpace vk K) (π₀ : IdealSheaf vk K) (V : ModelSpace vk K), IsGoodAtVerticalPoints X π₀ V →
    ∀ R ∈ V, ∀ m ∈ monomials (pullback X π₀) R, ∀ m' ∈ monomials (pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ componentsThrough V (pullback X π₀) R, ord (pullback X π₀) ξ m ≤ ord (pullback X π₀) ξ m') := by
  intro K _ _ X π₀ V h R hR m hm m' hm'
  have hV := h.2.2.1
  have hπ := isCoherentIdealSheaf_pullback hI hVr h
  have hm0 := ne_zero_of_mem_monomials hm
  have key : ∀ ξ ∈ componentsThrough V (pullback X π₀) R, ∃ g, IsMonomialGenerator (pullback X π₀) ξ g ∧
      IsUnitIn ξ (m' / m / g ^ (ord (pullback X π₀) ξ m' - ord (pullback X π₀) ξ m)) := by
    rintro ξ ⟨hξV, hRξ, hc⟩
    obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
    obtain ⟨n, hn, hon⟩ := exists_ord_eq_of_mem_monomials hg (mem_monomials_of_le hI hV hπ hR hξV hRξ hm)
    obtain ⟨n', hn', hon'⟩ := exists_ord_eq_of_mem_monomials hg (mem_monomials_of_le hI hV hπ hR hξV hRξ hm')
    refine ⟨g, hg, ?_⟩
    rw [hon, hon']
    have h0 := ne_zero_of_isMonomialGenerator hg
    have e : m' / m / g ^ ((n' : ℤ) - n) = (m' / g ^ n') / (m / g ^ n) := by
      rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast]; field_simp
    rw [e]
    exact isUnitIn_div hn' hn
  constructor
  · intro hx ξ hξ
    obtain ⟨g, hg, hu⟩ := key ξ hξ
    have := nonneg_of_isUnitIn_div_zpow hg (hξ.2.1 hx) hu
    omega
  · intro hall
    have hpt := isPoint_of_mem_of_isSeparatedVariety hVr hV hR
    refine (hK.mem hpt).2 fun ξ hξ hdvr => ?_
    obtain ⟨hξV, hRξ⟩ := (hVr.gen hV hR).1 hξ
    have := isDiscreteValuationRing_of_isRankOneValuation hB hd (isPoint_of_mem_of_isSeparatedVariety hVr hV hξV) hdvr
    by_cases hc : pullback X π₀ ξ ⊆ nonunitsIn ξ
    · have hcomp : IsBoundaryComponent (pullback X π₀) ξ :=
        isBoundaryComponent_of_isDiscreteValuationRing (h.2.2.2.2.1 ξ hξV
          (isVertical_of_pullback_subset_nonunitsIn hB h hξV (hB.pt (isPoint_of_mem_of_isSeparatedVariety hVr hV hξV)).1 hc)) hc
      have hξc : ξ ∈ componentsThrough V (pullback X π₀) R := ⟨hξV, hRξ, hcomp⟩
      obtain ⟨g, hg, hu⟩ := key ξ hξc
      have hj := hall ξ hξc
      obtain ⟨j, hj'⟩ : ∃ j : ℕ, ord (pullback X π₀) ξ m' - ord (pullback X π₀) ξ m = j :=
        ⟨(ord (pullback X π₀) ξ m' - ord (pullback X π₀) ξ m).toNat, by omega⟩
      rw [hj', zpow_natCast] at hu
      have e : m' / m = m' / m / g ^ j * g ^ j := by
        have h0 := ne_zero_of_isMonomialGenerator hg
        field_simp
      rw [e]
      exact mul_mem hu.1 (pow_mem hg.1.1 j)
    · obtain ⟨f, hf, hfn⟩ := Set.not_subset.1 hc
      have hfξ : f ∈ ξ := (hI.at_pt (isOpenSubspace_self hVr hV) hπ hξV).1 hf
      have hfu : IsUnitIn ξ f := by
        by_contra hnu
        exact hfn ⟨hfξ, hnu⟩
      have hmξ := mem_monomials_of_le hI hV hπ hR hξV hRξ hm
      have hmξ' := mem_monomials_of_le hI hV hπ hR hξV hRξ hm'
      exact (isUnitIn_div (isUnitIn_of_mem_radical_singleton hmξ'.1 (hmξ'.2.2 hf) hfu)
        (isUnitIn_of_mem_radical_singleton hmξ.1 (hmξ.2.2 hf) hfu)).1

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.ComponentOrder
