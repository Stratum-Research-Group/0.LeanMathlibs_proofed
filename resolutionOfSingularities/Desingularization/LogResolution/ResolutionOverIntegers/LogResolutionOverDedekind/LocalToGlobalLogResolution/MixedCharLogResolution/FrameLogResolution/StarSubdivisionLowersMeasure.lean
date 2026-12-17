import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MaxMultiplicityStratum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CohenPowerSeriesBoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NonSncLocus
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex
open Desingularization.CommutativeAlgebraAndCones.RationalCones (ExistsNonzeroBoxPoint StarSubdivisionIndexLt)
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem starSubdivisionLowersMeasure_of_monoidPersistsOnBlowup (hL : ChartToricBoundaryLocalProperties.{u} p) (hSD : StarSubdivisionDictionaryOverZ.{u} p) (hNS : NonSncLiesOverZ.{u} p)
    (hMD : MonomialLatticeIndex.BoundaryMonoidPersistsOnBlowup.{u} p) : StarSubdivisionLowersMeasure.{u} p := by
  intro K _ _ _ F nD D V hG hSimp hns
  classical
  have hB := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms.{u} p
  have hN := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties.{u} p
  have hE : Desingularization.CommutativeAlgebraAndCones.RationalCones.ExistsNonzeroBoxPoint := Desingularization.CommutativeAlgebraAndCones.RationalCones.existsNonzeroBoxPoint
  have hS : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionIndexLt := Desingularization.CommutativeAlgebraAndCones.RationalCones.starSubdivisionIndexLt
  obtain ⟨R₀, hR₀s, hR₀m, hR₀ne⟩ := exists_stratum_index_eq_maxMultiplicity_of_not_isSncAt hL hG hSimp hns
  obtain ⟨η, hη, hR₀η, hst, w, hw0, hw1, hwz, h2⟩ := exists_le_isStratum_with_integral_weightedOrderSum hL hE hG hR₀s.1 (hSimp R₀ hR₀s.1) hR₀ne
  have hnsη : ∀ R ∈ V, R ≤ η → ¬ IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
    intro R hR hRη hsnc
    have htop := (hL.snc K F D V hG R hR).1 hsnc
    letI : Fintype (components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R) := (hL.fin K F D V hG R hR).fintype
    have hsubη : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η ⊆
        components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R :=
      fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
    obtain ⟨ξ₀, hξ₀⟩ := Set.nonempty_of_ncard_ne_zero
      (by omega : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.components V (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) D) η).ncard ≠ 0)
    have hint := exists_int_weightedSum_eq_of_mem_closure (extendWeightByZero (W := V) (R := R) w)
      (ToricResolution.tropicalization V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R ''
        boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R)
      (fun s hs => by
        obtain ⟨m, hm, rfl⟩ := hs
        obtain ⟨z, hz⟩ := hwz m (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex.mem_boundaryMonoid_of_le hG hR hη hRη hm)
        exact ⟨z, by rw [← hz, weightedOrderSum_eq_sum_extendWeightByZero (W := V) (R := R) hsubη]; rfl⟩)
      (Pi.single ⟨ξ₀, hsubη hξ₀⟩ 1) (by
        show Pi.single _ 1 ∈ monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R
        rw [htop]; trivial)
    obtain ⟨z, hz⟩ := hint
    rw [Finset.sum_eq_single (⟨ξ₀, hsubη hξ₀⟩ : components V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R)
      (fun j _ hj => by simp [hj]) (by simp)] at hz
    have e : extendWeightByZero (W := V) (R := R) w ⟨ξ₀, hsubη hξ₀⟩ = w ⟨ξ₀, hξ₀⟩ := by simp [extendWeightByZero, hξ₀]
    simp only [Pi.single_eq_same, Int.cast_one, mul_one, e] at hz
    have a1 : (0 : ℚ) < z := hz ▸ hw0 _
    have a2 : (z : ℚ) < 1 := hz ▸ hw1 _
    have b1 : 0 < z := by exact_mod_cast a1
    have b2 : z < 1 := by exact_mod_cast a2
    omega
  have hηZ : (1 : K) ∉ pullback F.X F.π η := hNS K F D V hG η hη (hnsη η hη le_rfl)
  obtain ⟨N₀, hN₀, hall⟩ := hSD K F D V hG η hη hηZ hst w hw0 hwz h2
  obtain ⟨hJ, hJm, hJc, hJd⟩ := hall N₀ hN₀ dvd_rfl
  have hunit : ∀ R ∈ V, ¬ R ≤ η →
      starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀ R = spanIn R {1} := by
    intro R hR h
    exact spanIn_eq_spanIn_one_of_one_mem ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex.one_mem_boundaryMonoid hG hR, fun h' => absurd h' h⟩ (fun m hm => hm.1.1)
  have hsncJ : ∀ R ∈ V, IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R →
      (1 : K) ∈ starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀ R := by
    intro R hR hsnc
    by_cases hRη : R ≤ η
    · exact absurd hsnc (hnsη R hR hRη)
    · rw [hunit R hR hRη]
      exact Submodule.subset_span rfl
  have hGN : IsGoodChartSpace p F D (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀)) :=
    hL.goodSet_normalizedBlowup K F D V _ hG hJc hJ hJm
  have hnotin : ∀ R ∈ V, R ≤ η →
      R ∉ normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀) := by
    intro R hR hRη hRn
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ξ', c, -, hξ'V, hcomps, -⟩ :=
      hJd R hR hRη R hRn (VarietyProperties.dominates_refl R)
    have : ξ' ∈ components (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R := by
      rw [hcomps]; exact Set.mem_insert _ _
    rw [← components_eq_of_mem_of_mem hB hG.2.2.1 hGN.2.2.1 hR hRn] at this
    exact hξ'V this.1
  have hnew : ∀ R' ∈ normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀), R' ∉ V →
      (monomialLattice (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').FiniteIndex ∧
      (monomialLattice (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').index <
        maxMultiplicity V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) := by
    intro R' hR' hR'V
    obtain ⟨R, hR, j, -, -, A, -, -, hd⟩ := id hR'
    by_cases hRη : R ≤ η
    · obtain ⟨-, hmono, ρ, -, hRρ, -, -, -, hnot, ξ', c, hc, -, hcomps, hord⟩ :=
        hJd R hR hRη R' hR' hd
      have key := finiteIndex_and_index_lt_of_dominates hL hS hG hGN w hw0 hw1 hR hRη (hSimp R hR) hR' hd
        (hMD K F D V _ hG hGN hJ hJc R hR R' hR' hd) hmono hRρ hnot hc hcomps hord
      obtain ⟨ηR, hηR, -, -, hdvd⟩ := exists_mem_strata_le_components_eq_index_dvd hL hG hR
      refine ⟨key.1, lt_of_lt_of_le key.2 ?_⟩
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (AddSubgroup.finiteIndex_iff.1 (hSimp ηR hηR.1))) hdvd).trans
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex.index_monomialLattice_le_maxMultiplicity hL hG hηR)
    · exfalso; apply hR'V
      obtain ⟨s, hs, -, hsp⟩ := (hN.at_pt hG.2.2.1 hJ hR (hunit R hR hRη)).1 ⟨hR', hd.1⟩
      rw [Set.mem_singleton_iff] at hs
      rw [hs, normalizedBlowupChart_singleton_one hB (isChartPoint_of_mem hG.2.2.1 hR)] at hsp
      exact ((VarietyProperties.mem_spec_iff hB hG.2.2.1 hR).1 hsp).1
  have hold : ∀ R' ∈ V, R' ∈ normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀) →
      (monomialLattice (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').index =
        (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').index ∧
      ((monomialLattice (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').FiniteIndex ↔
        (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').FiniteIndex) := by
    intro R' hV hn
    rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
    have := orderLattice_index_congr (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) _ _
      (components_eq_of_mem_of_mem (π := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) hB hG.2.2.1 hGN.2.2.1 hV hn)
      (boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R')
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀, hJ, hJm, hJc, hGN, ?_, ?_, ?_⟩
  · intro R' hR'
    by_cases hR'V : R' ∈ V
    · exact (hold R' hR'V hR').2.2 (hSimp R' hR'V)
    · exact (hnew R' hR' hR'V).1
  · have hle : maxMultiplicity (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
        (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ≤
        maxMultiplicity V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) := by
      apply csSup_le'
      rintro _ ⟨R', hR's, rfl⟩
      by_cases hR'V : R' ∈ V
      · show (monomialLattice _ _ R').index ≤ _
        rw [(hold R' hR'V hR's.1).1]; exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex.index_monomialLattice_le_maxMultiplicity hL hG ⟨hR'V, hR's.2⟩
      · exact (hnew R' hR's.1 hR'V).2.le
    unfold multiplicityMeasure
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le hle with hlt | heq
    · left; exact hlt
    · right
      refine ⟨heq, ?_⟩
      have hsub : strata (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
          (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ∩
          {R | (monomialLattice (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
            (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).index =
            maxMultiplicity (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
              (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)} ⊆
          strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) ∩
            {R | (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R).index =
              maxMultiplicity V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)} := by
        rintro R' ⟨hR's, hidx⟩
        by_cases hR'V : R' ∈ V
        · refine ⟨⟨hR'V, hR's.2⟩, ?_⟩
          show (monomialLattice V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').index =
            maxMultiplicity V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D)
          rw [← (hold R' hR'V hR's.1).1, ← heq]; exact hidx
        · exfalso
          have := (hnew R' hR's.1 hR'V).2
          rw [show (monomialLattice (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
              (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) R').index =
            maxMultiplicity (normalizedBlowup V (starIdeal V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) η w N₀))
              (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D) from hidx,
            heq] at this
          exact lt_irrefl _ this
      apply Set.ncard_lt_ncard _ ((Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialLatticeIndex.strata_finite hL hG).inter_of_left _)
      rw [Set.ssubset_iff_of_subset hsub]
      exact ⟨R₀, ⟨hR₀s, hR₀m⟩, fun h => hnotin R₀ hR₀s.1 hR₀η h.1.1⟩
  · exact hsncJ

theorem starSubdivisionLowersMeasure_of_dictionaryOverZ (hL : ChartToricBoundaryLocalProperties.{u} p) (hSD : StarSubdivisionDictionaryOverZ.{u} p) : StarSubdivisionLowersMeasure.{u} p :=
  starSubdivisionLowersMeasure_of_monoidPersistsOnBlowup p hL hSD (nonSncLiesOverZ p) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.boundaryMonoidSubsetOfDominates_of_cohenPowerSeriesBase p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
