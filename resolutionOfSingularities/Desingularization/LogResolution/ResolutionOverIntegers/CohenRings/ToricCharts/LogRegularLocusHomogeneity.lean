import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LaurentExtensionLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.OpennessOfLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.BlowupFoundationsOfFrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPointLocalCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GoodDescentFromGaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLogRegularLocus
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtensionPrincipalDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussPrimeKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussExtensionRegularityDescent
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization MvPolynomial DirectSum
  IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (ExistsToricChartOfPrincipal ToricChartBaseChange ToricChartIsLogRegular)

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ee m : ℕ} {sb : Fin ee → Λ} {t : Fin m → Λ} {ph : Λ →+* Λ}

theorem goodDescendsFromGaussPoint (hFrobeniusLiftBase : FrobeniusLiftBase Λ p κ red sb t ph) : GoodDescendsFromGaussPoint Λ := by
  have := hFrobeniusLiftBase.isDomain
  have := hFrobeniusLiftBase.noeth
  have := hFrobeniusLiftBase.charZero
  exact goodDescendsFromGaussPoint_of_gaussExtension Λ (gaussExtensionPrincipalDescent Λ) (gaussExtensionKrullDimEq Λ) (gaussExtensionRegularityDescent Λ)

theorem isCoveredByHomogeneousCharts_logRegularLocus (hFrobeniusLiftBase : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ) (hToricBaseChange : ToricChartBaseChange Λ) (hTG : ToricChartIsLogRegular Λ)
    (hB : ChartAxioms Λ) (hGr : GradingProperties Λ) (hMo : ModelProperties Λ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) (hDG : GoodDescendsFromGaussPoint Λ) {K : Type u} [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t) {W : PointSpace Λ K} (hW : F.IsBlowupModel W)
    (hPS : ∀ R ∈ W, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R) :
    F.G.IsCoveredByHomogeneousCharts {R ∈ W | IsLogRegular (pullback F.X F.π) R} := by
  rintro R ⟨hRW, hgood⟩
  obtain ⟨-, hInv, -, hQ, -, -⟩ := hMo.var hW
  obtain ⟨A, hA, hGA, hRA, hAW⟩ := hInv R hRW
  obtain ⟨S, hSA, hShom, hSsp⟩ := hQ.2.1 A hA hGA hAW
  have hg : IsGeneratedOn A (pullback F.X F.π) S := ⟨hSA, hSsp⟩
  have hp : ∀ R' ∈ spec A, (F.p : K) ∈ pullback F.X F.π R' := fun R' h => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.residueChar_mem_pullback hMo hW (hAW h)
  have htp : ∀ R' ∈ spec A, ∀ i, algebraMap Λ K (t i) ∈ pullback F.X F.π R' :=
    fun R' h i => algebraMap_mem_pullback_boundaryIdeal t hMo hBoundaryContainsParameters hW (hAW h) i
  have hAle : ∀ Q ∈ spec A, A ≤ Q := fun Q h => ((hB.spec_iff.1 h).2).1
  have hopen : ∀ Q ∈ spec A, IsLogRegular (pullback F.X F.π) Q →
      ∃ s ∈ A, IsUnitIn Q s ∧ ∀ Q' ∈ spec A, IsUnitIn Q' s → IsLogRegular (pullback F.X F.π) Q' := by
    intro Q hQA hQg
    obtain ⟨Sf, hSff, hSfA, -, hSfsp⟩ := hQ.1 A hA hAW
    obtain ⟨s, hsA, hu, hall⟩ := hGN K _ A Q Sf F.p F.p_prime F.p_nonunit hA hQA hSff ⟨hSfA, hSfsp⟩ hp htp hQg
      (hPS Q (hAW hQA) hQg)
    refine ⟨s, hsA, hu, fun Q' hQ' hu' => ?_⟩
    have hQ'a : Q' ∈ spec (away A s) := by rw [(hB.away_chart hA hsA hu.2.1).2]; exact ⟨hQ', hu'⟩
    by_cases h1 : (1 : K) ∈ pullback F.X F.π Q'
    · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.isLogRegular_of_one_mem_pullback hB hMo hW (hAW hQ') h1
    · exact hall Q' hQ'a h1
  have hMaxContactCover : ∀ Q ∈ spec A, ¬ IsLogRegular (pullback F.X F.π) Q → ∀ h ∈ A,
      (∀ Q' ∈ spec A, ¬ IsLogRegular (pullback F.X F.π) Q' → h ∈ nonUnitsIn Q') → ∀ (t : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → K),
      (∀ l, c l ∈ F.G.pc l ∧ c l ∈ A) → h = ∑ l ∈ t, c l → ∀ l ∈ t, c l ∈ nonUnitsIn Q := by
    intro Q hQA hbad h _ hI t c hc hsum
    have : IsLocalRing Q := hB.loc_iff.1 (hB.spec_iff.1 hQA).1
    obtain ⟨R₁, hR₁, hlies⟩ := exists_mem_spec_isLocalOver_gaussPoint F.G hB hGA hQA
    have hR₁bad : ¬ IsLogRegular (pullback F.X F.π) R₁ := by
      intro hg1
      have hup := isLogRegular_extendBoundary_laurentExtension hFrobeniusLiftBase hE hToricBaseChange hTG K (RationalFunctionField K j) j (coactionAlgHom F.G) torusVar (isRationalFunctionExtension_coactionAlgHom F.G) (pullback F.X F.π) A S F.p F.p_prime
        F.p_nonunit hA hg hp htp R₁ hR₁ (gaussPoint Q) (by rw [laurentExtension_coactionAlgHom_eq_inclusionAlgHom F.G hGA]; exact gaussPoint_mem_spec hB hQA) hlies hg1
        (hPS R₁ (hAW hR₁) hg1)
      have hup' : IsLogRegular (extendBoundary (inclusionAlgHom (k := Λ)) S) (gaussPoint (j := j) Q) := by
        unfold IsLogRegular at hup ⊢
        rwa [extendBoundary_coactionAlgHom_eq_inclusionAlgHom F.G hShom torusVar_mem_gaussPoint inv_torusVar_mem_gaussPoint] at hup
      exact hbad (hDG K j (pullback F.X F.π) A S F.p F.p_prime F.p_nonunit hA hg hp Q this hQA hup')
    have hk := hlies.2 h (hI R₁ hR₁ hR₁bad)
    rw [coactionAlgHom_apply, hsum, map_sum, Finset.sum_congr rfl fun l _ => coaction_of_mem_piece F.G (hc l).1] at hk
    exact mem_nonUnitsIn_of_sum_mem_nonUnitsIn_gaussPoint hB t c (fun l => hAle Q hQA (hc l).2) hk
  obtain ⟨s, hsA, hsu, hsgood⟩ := hopen R hRA hgood
  have hsI : ∀ Q' ∈ spec A, ¬ IsLogRegular (pullback F.X F.π) Q' → s ∈ nonUnitsIn Q' :=
    fun Q' hQ' hb => ⟨hAle Q' hQ' hsA, fun hu => hb (hsgood Q' hQ' hu)⟩
  obtain ⟨t, c, hc, hsum⟩ := exists_sum_piece_of_mem hGA hsA
  have hex : ∃ l ∈ t, IsUnitIn R (c l) := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hloc := (hB.spec_iff.1 hRA).1
    have hmem : s ∈ spanIn R (nonUnitsIn R) := by
      rw [hsum]
      exact Submodule.sum_mem _ fun l hl =>
        Submodule.subset_span ⟨hAle R hRA (hc l).2, hno l hl⟩
    rw [hB.nonU_add hloc] at hmem
    exact hmem.2 hsu
  obtain ⟨l0, hl0, hu0⟩ := hex
  have hcI : ∀ Q' ∈ spec A, ¬ IsLogRegular (pullback F.X F.π) Q' → c l0 ∈ nonUnitsIn Q' :=
    fun Q' hQ' hb => hMaxContactCover Q' hQ' hb s hsA hsI t c hc hsum l0 hl0
  have hac := hB.away_chart hA (hc l0).2 hu0.2.1
  refine ⟨away A (c l0), hac.1, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties.isHomogeneous_away hGr hGA ⟨l0, (hc l0).1⟩, by rw [hac.2]; exact ⟨hRA, hu0⟩,
    fun Q hQ => ?_⟩
  rw [hac.2] at hQ
  exact ⟨hAW hQ.1, by_contra fun hb => (hcI Q hQ.1 hb).2 hQ.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.logRegularLocusHomogeneous_of_normalizationFinite (hNF : NormalizationFinite Λ) (hFrobeniusLiftBase : FrobeniusLiftBase Λ p κ red sb t ph) (hE : ExistsToricChartOfPrincipal Λ)
    (hToricBaseChange : ToricChartBaseChange Λ) (hTG : ToricChartIsLogRegular Λ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) : LogRegularLocusHomogeneous Λ t := by
  intro K _ _ _ j F hBoundaryContainsParameters W hW hPS
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent.isCoveredByHomogeneousCharts_logRegularLocus hFrobeniusLiftBase hE hToricBaseChange hTG (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.chartAxioms_of_frobeniusLiftBase hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.gradingProperties_of_frobeniusLiftBase hFrobeniusLiftBase) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.modelProperties_of_frobeniusLiftBase hNF hFrobeniusLiftBase) hGN (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent.goodDescendsFromGaussPoint hFrobeniusLiftBase) hBoundaryContainsParameters hW hPS

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.GaussPointDescent
