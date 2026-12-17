import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ShrinkingNonSimplicialStrata
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.DecreasingMultiplicityMeasure
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u

variable (k : Type u) [CommRing k] {mt : ℕ} (τ : Fin mt → k)

theorem toricPrincipalizationOfSncGoodLogSetting_of_toricResolution (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hm0 : MonomialIdealIntersectColonPrime k) (hL : LocalToricStructure k τ)
    (hT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfGoodLogSetting k τ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodLogSetting k τ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfSncGoodLogSetting k τ := by
  intro K _ _ _ X π₀ V Js hG hτ hs hJs
  have hX : IsNormalVariety X := hG.1
  have hπ : IsCoherentIdeal X π₀ := hG.2.1
  have hV : IsNormalVariety V := hG.2.2.1
  have hVX : LiesOver V X := hG.2.2.2.1
  have hπV : IsCoherentIdeal V (pullback X π₀) := OrderLattice.isCoherentIdeal_pullback hI hG
  have hρ : IsCoherentIdeal V (radicalIdeal (pullback X π₀)) := (hI.ops hπV hπV).2.2.2.1
  have hdR : ∀ R : Subalgebra k K, Dominates R R := fun R => VarietyProperties.dominates_refl R
  have hlocV : ∀ R ∈ V, IsLocalSubalgebra R := fun R hR => (hB.pt (isChartPoint_of_mem hV hR)).1
  have hsubπ : ∀ S, pullback X π₀ S ⊆ S := pullback_apply_subset hX hπ
  have hsubρ : ∀ S, pullback V (radicalIdeal (pullback X π₀)) S ⊆ S := pullback_apply_subset hV hρ
  have hradV : ∀ R ∈ V, radicalIn R (pullback V (radicalIdeal (pullback X π₀)) R) = radicalIn R (pullback X π₀ R) :=
    fun R hR => radicalIn_pullback_radicalIdeal_eq hI hX hπ hV hVX (hlocV R hR) ⟨R, hR, hdR R⟩
  obtain ⟨p, hp, hpu, hpX⟩ := hG.2.2.2.2.2.1
  have hpV : ∀ R ∈ V, (p : K) ∈ radicalIdeal (pullback X π₀) R := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hVX R hR
    have : (p : K) ∈ pullback X π₀ R := Submodule.subset_span ⟨R₀, hR₀, hd, hpX R₀ hR₀⟩
    exact subset_radicalIn (hsubπ R) this
  have hτV : ∀ R ∈ V, ∀ i, algebraMap k K (τ i) ∈ radicalIdeal (pullback X π₀) R := by
    intro R hR i
    obtain ⟨R₀, hR₀, hd⟩ := hVX R hR
    have : algebraMap k K (τ i) ∈ pullback X π₀ R := Submodule.subset_span ⟨R₀, hR₀, hd, hτ R₀ hR₀ i⟩
    exact subset_radicalIn (hsubπ R) this
  have hprincV : ∀ R ∈ V, IsPrincipalAt (pullback V (radicalIdeal (pullback X π₀))) R := by
    intro R hR
    obtain ⟨g, hg⟩ := exists_radicalIn_eq_spanIn_singleton_of_isSncAt hm0 (isChartPoint_of_mem hV hR) (hs R hR)
    refine ⟨g, ?_⟩
    rw [hI.pull_at hV hR (hlocV R hR) (hdR R)]
    show spanIn R (radicalIn R (pullback X π₀ R)) = _
    rw [spanIn_radicalIn, hg]
  have hG' : IsGoodLogSetting V (radicalIdeal (pullback X π₀)) V := by
    refine ⟨hV, hρ, hV, fun R hR => ⟨R, hR, hdR R⟩, fun R hR => ?_, ⟨p, hp, hpu, hpV⟩,
      fun R hR => Or.inl (hprincV R hR)⟩
    obtain ⟨C, -⟩ := hs R hR
    exact isLogRegular_of_radicalIn_eq (hsubπ R) (hradV R hR).symm ⟨C⟩
  have hm : IsCoherentIdeal V (listProdIdeal Js) := isCoherentIdeal_listProdIdeal hI Js (fun J hJ => (hJs J hJ).1)
  have hmm : ∀ R ∈ V, IsMonomialIdealAt (pullback V (radicalIdeal (pullback X π₀))) (listProdIdeal Js) R := fun R hR =>
    isMonomialIdealAt_of_radicalIn_eq (hsubπ R) (hsubρ R) (hradV R hR).symm
      (isMonomialIdealAt_listProdIdeal hX hπ Js (fun J hJ => (hJs J hJ).2 R hR))
  have hG₁ : IsGoodLogSetting V (radicalIdeal (pullback X π₀)) (normalizedBlowup V (listProdIdeal Js)) :=
    hL.isGoodLogSetting_normalizedBlowup K V (radicalIdeal (pullback X π₀)) V (listProdIdeal Js) hG' hτV hm hmm (fun R hR => Or.inr (hprincV R hR))
  obtain ⟨V₂, hb₂, hs₂, hp₂⟩ := hT K V (radicalIdeal (pullback X π₀)) (normalizedBlowup V (listProdIdeal Js)) hG₁ hτV
  obtain ⟨m', hm'I, hm'm, hV₂⟩ :=
    hC K V (radicalIdeal (pullback X π₀)) V (normalizedBlowup V (listProdIdeal Js)) V₂ hG' hτV ⟨listProdIdeal Js, hm, hmm, rfl⟩ hb₂
  obtain ⟨m'', -, -, hV₂'⟩ := hb₂
  have hV₁ : IsNormalVariety (normalizedBlowup V (listProdIdeal Js)) := (hN.var hV hm).1
  have hO : LiesOver (normalizedBlowup V (listProdIdeal Js)) V := fun R' h => exists_dominates_of_mem_normalizedBlowup h
  refine ⟨V₂, ⟨m', hm'I, fun R hR => isMonomialIdealAt_of_radicalIn_eq (hsubρ R) (hsubπ R) (hradV R hR) (hm'm R hR), hV₂⟩,
    fun R' hR' => ⟨?_, fun J hJ => ?_⟩, fun R hR hpR => ?_⟩
  · have hd : ∃ R ∈ V, Dominates R' R := by rw [hV₂] at hR'; exact exists_dominates_of_mem_normalizedBlowup hR'
    have hl : IsLocalSubalgebra R' := by rw [hV₂] at hR'; exact isLocalSubalgebra_of_mem_normalizedBlowup hB hR'
    exact isSncAt_of_radicalIn_eq (hsubρ R') (radicalIn_pullback_radicalIdeal_eq hI hX hπ hV hVX hl hd) (hs₂ R' hR')
  · have hd : ∃ R ∈ V, Dominates R' R := by rw [hV₂] at hR'; exact exists_dominates_of_mem_normalizedBlowup hR'
    have hl : IsLocalSubalgebra R' := by rw [hV₂] at hR'; exact isLocalSubalgebra_of_mem_normalizedBlowup hB hR'
    rw [hV₂'] at hR'
    obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominates_of_mem_normalizedBlowup hR'
    have hp₁ : IsPrincipalAt (pullback V (listProdIdeal Js)) R₁ := (hN.var hV hm).2.2.1 R₁ hR₁
    obtain ⟨g, hg⟩ := isPrincipalAt_pullback_of_dominates hI hV hV₁ hO hR₁ hl hd₁ hp₁
    obtain ⟨R₀, hR₀, hd₀⟩ := hd
    exact isPrincipalAt_pullback_of_listProdIdeal hI hB hV hl ⟨R₀, hR₀, hd₀⟩ Js g (ne_zero_of_pullback_eq_spanIn hV hm hR₀ hd₀ hg) hg J hJ
  · have h1 : R ∈ normalizedBlowup V (listProdIdeal Js) := (hN.of_princ hV hm hR).2 (isPrincipalAt_listProdIdeal Js hpR)
    exact hp₂ R h1 (isSncAt_of_radicalIn_eq (hsubπ R) (hradV R hR).symm (hs R hR))

theorem toricResolutionOfGoodLogSetting_of_exists_blowup (hL : LocalToricStructure k τ) (hP1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupShrinkingNonSimplicialStrata k τ) (hP2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupDecreasingMultiplicityMeasure k τ)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodLogSetting k τ) (hN : NormalizedBlowupProperties k) (hB : ChartAxioms k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfGoodLogSetting k τ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.ToricResolutionByLogBlowups.toricResolutionOfGoodLogSetting_of_exists_blowup hL hP1 hP2 hC hN hB

theorem isLogBlowupTransOfGoodLogSetting_of_goodOverBase (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase k τ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodLogSetting k τ := by
  intro K _ _ _ X π₀ V V₁ V₂ hG hτ h1 h2
  obtain ⟨p, hp, hpu, hpX⟩ := hG.2.2.2.2.2.1
  exact h K X π₀ V V₁ V₂ p hp hpu hpX hτ ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1⟩ hG.2.2.2.2.2.2 h1 h2

theorem toricResolutionPrincipalization_of_starSubdivision (hB : ChartAxioms k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hL : LocalToricStructure k τ)
    (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.StarSubdivisionDescription k τ) (hPS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfSncGoodLogSetting k τ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase k τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricResolutionPrincipalization k τ :=
  ToricResolutionByLogBlowups.toricResolutionPrincipalization_of_toricResolution (toricResolutionOfGoodLogSetting_of_exists_blowup k τ hL (existsBlowupShrinkingNonSimplicialStrata_of_starSubdivision k τ hB hVr hI hN hL hD Desingularization.CommutativeAlgebraAndCones.RationalCones.starSubdivisionFiniteIndexIff)
    (existsBlowupDecreasingMultiplicityMeasure_of_starSubdivision k τ hB hI hN hL hD Desingularization.CommutativeAlgebraAndCones.RationalCones.existsNonzeroBoxPoint Desingularization.CommutativeAlgebraAndCones.RationalCones.starSubdivisionIndexLt) (isLogBlowupTransOfGoodLogSetting_of_goodOverBase k τ hC) hN hB)
    hPS (isLogBlowupTransOfGoodLogSetting_of_goodOverBase k τ hC) hN hB hI

theorem toricPrincipalizationOfGoodOverBase_of_snc (hB : ChartAxioms k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hL : LocalToricStructure k τ)
    (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.StarSubdivisionDescription k τ) (hPS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfSncGoodLogSetting k τ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase k τ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k τ := by
  intro K _ _ _ X π₀ V Js p hp hpu hpX hτ hG hPr hJs
  exact toricResolutionPrincipalization_of_starSubdivision k τ hB hVr hI hN hL hD hPS hC K X π₀ V Js
    ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2, ⟨p, hp, hpu, hpX⟩, hPr⟩ hτ hJs

theorem toricPrincipalizationOfGoodOverBase_of_monomialColonPrime (hB : ChartAxioms k) (hVr : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hm0 : MonomialIdealIntersectColonPrime k) (hL : LocalToricStructure k τ)
    (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.StarSubdivisionDescription k τ) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.IsLogBlowupTransOfGoodOverBase k τ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricPrincipalizationOfGoodOverBase k τ :=
  toricPrincipalizationOfGoodOverBase_of_snc k τ hB hVr hI hN hL hD
    (toricPrincipalizationOfSncGoodLogSetting_of_toricResolution k τ hB hI hN hm0 hL
      (toricResolutionOfGoodLogSetting_of_exists_blowup k τ hL (existsBlowupShrinkingNonSimplicialStrata_of_starSubdivision k τ hB hVr hI hN hL hD Desingularization.CommutativeAlgebraAndCones.RationalCones.starSubdivisionFiniteIndexIff)
        (existsBlowupDecreasingMultiplicityMeasure_of_starSubdivision k τ hB hI hN hL hD Desingularization.CommutativeAlgebraAndCones.RationalCones.existsNonzeroBoxPoint Desingularization.CommutativeAlgebraAndCones.RationalCones.starSubdivisionIndexLt) (isLogBlowupTransOfGoodLogSetting_of_goodOverBase k τ hC) hN hB)
      (isLogBlowupTransOfGoodLogSetting_of_goodOverBase k τ hC)) hC

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
