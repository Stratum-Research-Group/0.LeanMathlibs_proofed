import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k : Type u} [Field k]

theorem components_finite (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hK : KrullProperty k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, (components V (Desingularization.LogRegularModels.pullback X π₀) R).Finite := by
  intro K _ _ X π₀ V h R hR
  have hV := h.2.2.1
  have hπ := isIdealSheaf_pullback hI hVr h
  obtain ⟨A, hA, hRA, hAV⟩ := hVr.pt hV hR
  obtain ⟨S, _, hSA, ⟨f, hfS, hf0⟩, hgen⟩ := hπ A hA hAV
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  refine (hK.fin (hB.chart hA).1 (hSA hfS) hf0).subset ?_
  rintro ξ ⟨hξV, hRξ, hc⟩
  have hξA : ξ ∈ Desingularization.LogRegularModels.spec A := hVr.chart_mem hV hAV hξV (hAR.trans hRξ)
  refine ⟨hξA, isDiscreteValuationRing_of_isBoundaryComponent hB hK ⟨A, hA, hξA⟩ hc, fun hu => ?_⟩
  have : f ∈ Desingularization.LogRegularModels.pullback X π₀ ξ := by rw [hgen ξ hξA]; exact subset_spanIn _ _ hfS
  exact (subset_nonUnits_of_isBoundaryComponent hc this).2 hu

theorem div_mem_iff_ord_le (hI : CoherentIdealProperties k) (hVr : NormalVarietyProperties k) (hK : KrullProperty k) :
    ∀ (K : Type u) [Field K] [Algebra k K] (X : Desingularization.LogRegularModels.Model k K) (π₀ : Desingularization.LogRegularModels.IdealSheaf k K) (V : Desingularization.LogRegularModels.Model k K), IsGoodModelOver X π₀ V →
    ∀ R ∈ V, ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R,
      (m' / m ∈ R ↔ ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ord (Desingularization.LogRegularModels.pullback X π₀) ξ m ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ m') := by
  intro K _ _ X π₀ V h R hR m hm m' hm'
  have hV := h.2.2.1
  have hπ := isIdealSheaf_pullback hI hVr h
  have hm0 := ne_zero_of_mem_monomials hm
  have key : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R, ∃ g, IsMonomialGenerator (Desingularization.LogRegularModels.pullback X π₀) ξ g ∧
      Desingularization.LogRegularModels.IsUnitIn ξ (m' / m / g ^ (ord (Desingularization.LogRegularModels.pullback X π₀) ξ m' - ord (Desingularization.LogRegularModels.pullback X π₀) ξ m)) := by
    rintro ξ ⟨hξV, hRξ, hc⟩
    obtain ⟨g, hg⟩ := exists_isMonomialGenerator_of_isBoundaryComponent hc
    obtain ⟨n, hn, hon⟩ := exists_ord_eq_natCast_of_mem_monomials hg (mem_monomials_of_le hI hV hπ hR hξV hRξ hm)
    obtain ⟨n', hn', hon'⟩ := exists_ord_eq_natCast_of_mem_monomials hg (mem_monomials_of_le hI hV hπ hR hξV hRξ hm')
    refine ⟨g, hg, ?_⟩
    rw [hon, hon']
    have h0 := isMonomialGenerator_ne_zero hg
    have : m' / m / g ^ ((n' : ℤ) - n) = (m' / g ^ n') / (m / g ^ n) := by
      rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast]; field_simp
    rw [this]; exact isUnit_div hn' hn
  constructor
  · intro hx ξ hξ
    obtain ⟨g, hg, hu⟩ := key ξ hξ
    have := exponent_nonneg_of_isUnit_div_zpow hg (hξ.2.1 hx) hu
    omega
  · intro hall
    have hpt := isPoint_of_mem_variety hVr hV hR
    refine (hK.mem hpt).2 fun ξ hξ hdvr => ?_
    obtain ⟨hξV, hRξ⟩ := (hVr.gen hV hR).1 hξ
    by_cases hc : Desingularization.LogRegularModels.pullback X π₀ ξ ⊆ Desingularization.LogRegularModels.nonUnits ξ
    · have hcomp : IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ := isBoundaryComponent_of_isDiscreteValuationRing (h.2.2.2.2 ξ hξV) hc
      have hξc : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨hξV, hRξ, hcomp⟩
      obtain ⟨g, hg, hu⟩ := key ξ hξc
      have hj := hall ξ hξc
      obtain ⟨j, hj'⟩ : ∃ j : ℕ, ord (Desingularization.LogRegularModels.pullback X π₀) ξ m' - ord (Desingularization.LogRegularModels.pullback X π₀) ξ m = j :=
        ⟨(ord (Desingularization.LogRegularModels.pullback X π₀) ξ m' - ord (Desingularization.LogRegularModels.pullback X π₀) ξ m).toNat, by omega⟩
      rw [hj', zpow_natCast] at hu
      have : m' / m = m' / m / g ^ j * g ^ j := by
        have h0 := isMonomialGenerator_ne_zero hg
        field_simp
      rw [this]; exact mul_mem hu.1 (pow_mem hg.1.1 j)
    · obtain ⟨f, hf, hfn⟩ := Set.not_subset.1 hc
      have hfξ : f ∈ ξ := ((hI.at_pt (isOpenIn_self hVr hV) hπ hξV).1 hf)
      have hfu : Desingularization.LogRegularModels.IsUnitIn ξ f := by
        by_contra hnu; exact hfn ⟨hfξ, hnu⟩
      have hmξ := mem_monomials_of_le hI hV hπ hR hξV hRξ hm
      have hmξ' := mem_monomials_of_le hI hV hπ hR hξV hRξ hm'
      exact (isUnit_div (isUnit_of_mem_radical_span_singleton hmξ'.1 (hmξ'.2.2 hf) hfu) (isUnit_of_mem_radical_span_singleton hmξ.1 (hmξ.2.2 hf) hfu)).1

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators
