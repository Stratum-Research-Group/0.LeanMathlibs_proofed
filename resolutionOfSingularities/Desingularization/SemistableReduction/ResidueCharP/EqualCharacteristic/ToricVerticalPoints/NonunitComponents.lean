import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.LogChartTermDivision
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.NonunitsSpan
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
universe u
namespace VerticalUnits
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.GeneratedFaces
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma exists_component_not_isUnitIn_of_monomial (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hTermMemMonomialsNonUnit : LogCharts.TermMemMonomialsAndNonUnitIff vk) (hNoFreeCoord : LogCharts.NoFreeCoordOfRadicalMonomials vk)
    (hKr : KrullDomainProperty vk) (hD : Desingularization.SemistableReduction.LevelIdeals.IsDiscretelyValued vk) {X V : ModelSpace vk K} {π₀ : IdealSheaf vk K} (hGS : IsGoodAtVerticalPoints X π₀ V)
    {η : Subalgebra vk.integer K} (hηV : η ∈ V)
    {f : K} (hfM : f ∈ monomials (pullback X π₀) η) (hfN : ¬ IsUnitIn η f) :
    ∃ ξ ∈ componentsThrough V (pullback X π₀) η, ¬ IsUnitIn ξ f := by
  obtain ⟨hX, hπ₀, hVv, hOv, hgood, c0, hc0, hclt, hradc⟩ := hGS
  have hVo : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπ : IsCoherentIdealSheaf V (pullback X π₀) := (hI.pull_idl hX hVo hOv hπ₀).1
  obtain ⟨A, hA, hηA, -⟩ := hV.pt hVv hηV
  obtain ⟨ξ, hξη, hrk1, hfξ⟩ := hKr.ex ⟨A, hA, hηA⟩ ⟨hfM.1, hfN⟩ hfM.2.1
  have hξ := (hV.gen hVv hηV).mp hξη
  obtain ⟨Aξ, hAξ, hξAξ, -⟩ := hV.pt hVv hξ.1
  have hPtξ : IsPoint ξ := ⟨Aξ, hAξ, hξAξ⟩
  have hdvr : IsDiscreteValuationRing ξ := Desingularization.SemistableReduction.LevelIdeals.isDiscreteValuationRing_of_isRankOneValuation hB hD hPtξ hrk1
  have hfMξ := mem_monomials_pullback_of_le_of_isOver hB hV hI hX hπ₀ hVv hOv hηV hξ.1 hξ.2 hfM
  have hvξ : IsVertical ξ := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.VerticalUnits.isVertical_of_not_isUnitIn_monomial hc0 hclt (hradc ξ hξ.1) hfMξ hfξ
  have hNU := nonunitsIn_subset_radical_of_dvr hB ⟨hfMξ.1, hfξ⟩ hfMξ.2.1
  have hst : IsStratum (pullback X π₀) ξ := ⟨hgood ξ hξ.1 hvξ, fun x hx => radical_subset_radical_of_subset (by
      intro z hz; rw [Set.mem_singleton_iff.mp hz]; exact ⟨⟨hfMξ.1, hfξ⟩, hfMξ⟩) (hNU hx)⟩
  obtain ⟨C⟩ := hgood ξ hξ.1 hvξ
  have hC0 : C.c = 0 := hNoFreeCoord K (pullback X π₀) ξ hPtξ C hst.2
  have hLξ : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξAξ).1
  let T : Set K := {g | ∃ q ∈ polytopeMonoid vk C.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk C.t ∧ g = monomialTerm C.e q}
  have hmaxT : nonunitsIn ξ = span ξ T := by
    have : IsEmpty (Fin C.c) := by rw [hC0]; infer_instance
    rw [C.maxl, Set.range_eq_empty, Set.union_empty]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖM := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  obtain ⟨t, ⟨a₁, ha₁, ha₁1, ha₁0, rfl⟩, -, ht⟩ :=
    hB.gen_of_princ hLξ hϖ0 (hmaxT.symm.trans (nonunitsIn_eq_span_of_maximalIdeal_eq_span hB hϖM))
  have hmaxt : nonunitsIn ξ = span ξ {monomialTerm C.e a₁} := hmaxT.trans ht
  have hπξ : pullback X π₀ ξ ⊆ ξ := (hI.at_pt hVo hπ hξ.1).1
  obtain ⟨htM, htN⟩ := hTermMemMonomialsNonUnit K (pullback X π₀) ξ hPtξ hπξ C a₁ ha₁ ha₁1
  refine ⟨ξ, ⟨hξ.1, hξ.2, hst, monomialTerm C.e a₁, htM, (htN.mpr ha₁0).2, fun m hm => ?_⟩, hfξ⟩
  exact exists_isUnitIn_div_pow_of_dvr hB htM.1 hmaxt hm.1 hm.2.1

lemma le_of_mem_spec_of_not_isUnitIn_terms (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints vk) (hMonomialEqUnitMulTerm : LogCharts.MonomialEqUnitMulTerm vk) {π : IdealSheaf vk K}
    {V : ModelSpace vk K} (hVv : IsSeparatedVariety V) {A' : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : LogCharts.IsLogChart π A' e Q y W a₀) (hA'V : spec A' ⊆ V) {ξ ηG : Subalgebra vk.integer K} (hξV : ξ ∈ V)
    (hA'ξ : A' ≤ ξ) (hst : IsStratum π ξ) (hηGs : ηG ∈ spec ξ)
    (hnu : ∀ b ∈ Q, b.1 ≠ 0 → ¬ IsUnitIn ξ (monomialTerm e b) → ¬ IsUnitIn ηG (monomialTerm e b))
    (hξv : ∀ z ∈ monomials π ξ, ¬ IsUnitIn ξ z → IsVertical ξ) : ηG ≤ ξ := by
  have hξA' : ξ ∈ spec A' := hV.chart_mem hVv hA'V hξV hA'ξ
  obtain ⟨hLηG, hξηG, hloc⟩ := hB.spec_iff.mp hηGs
  have hmono : ∀ z ∈ nonunitsIn ξ ∩ monomials π ξ, z ∈ nonunitsIn ηG := by
    rintro z ⟨hzN, hzM⟩
    obtain ⟨b, hb, hb1, hu⟩ := Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata.VerticalUnits.exists_term_isUnitIn_div_of_isLogChart hCG hMonomialEqUnitMulTerm hL hξA' (hξv z hzM hzN.2) hzM
    have hb0 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hb1
    have hbn : ¬ IsUnitIn ξ (monomialTerm e b) := fun h => hzN.2 (isUnitIn_of_div hb0 hu h)
    refine ⟨hξηG hzN.1, fun hzU => hnu b hb hb1 hbn ?_⟩
    have h1 := isUnitIn_div hzU (isUnitIn_mono hξηG hu)
    have e1 : z / (z / monomialTerm e b) = monomialTerm e b := by field_simp [hzU.2.1]
    rwa [e1] at h1
  intro w hw
  obtain ⟨a', ha', b', hb', hb'U, rfl⟩ := hloc w hw
  have hb'ξ : IsUnitIn ξ b' := by
    by_contra hn
    obtain ⟨-, n, hn'⟩ := hst.2 ⟨hb', hn⟩
    have h2 : span ξ (nonunitsIn ξ ∩ monomials π ξ) ⊆ nonunitsIn ηG := by
      intro w hw
      rw [← hB.nonU_add hLηG]
      exact span_subset_span_of_le hξηG _ (span_mono hmono hw)
    exact (h2 hn').2 (isUnitIn_pow hb'U n)
  rw [div_eq_mul_inv]
  exact ξ.mul_mem ha' hb'ξ.2.2
end
end VerticalUnits
end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.VerticalStrata
