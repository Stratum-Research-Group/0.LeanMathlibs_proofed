import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.MonomialLatticeIndex
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.MaxMultiplicityStrata
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.MonomialLatticeIndex
open Desingularization.CommutativeAlgebraAndCones.RationalCones (StarSubdivisionIndexLt ExistsNonzeroBoxPoint)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u

theorem existsBlowupDecreasingMultiplicityMeasure_of_starSubdivision (k : Type u) [CommRing k] {mt : ℕ} (τ : Fin mt → k) (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hL : LocalToricStructure k τ)
    (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision.StarSubdivisionDescription k τ) (hE : Desingularization.CommutativeAlgebraAndCones.RationalCones.ExistsNonzeroBoxPoint) (hS : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionIndexLt) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ExistsBlowupDecreasingMultiplicityMeasure k τ := by
  intro K _ _ _ X π₀ V hG hτ hSimp hns
  classical
  obtain ⟨R₀, hR₀s, hR₀m, hR₀ne⟩ := exists_mem_strata_maxMultiplicity_ne_top hI hL hG hτ hSimp hns
  obtain ⟨η, hη, hR₀η, hst, w, hw0, hw1, hwz, h2⟩ :=
    exists_stratum_weights_of_monomialLattice_ne_top hI hL hE hG hτ hR₀s.1 (hSimp R₀ hR₀s.1) hR₀ne
  obtain ⟨N₀, hN₀, hall⟩ := hD K X π₀ V ⟨hG, hτ⟩ η hη hst w hw0 hwz h2
  obtain ⟨hJ, hJm, hJd⟩ := hall N₀ hN₀ dvd_rfl
  have hunit : ∀ R ∈ V, ¬ R ≤ η → starIdeal V (pullback X π₀) η w N₀ R = spanIn R {1} := by
    intro R hR h
    exact spanIn_eq_spanIn_one_of_one_mem ⟨one_mem_boundaryMonoid hI hG hR, fun h' => absurd h' h⟩ (fun m hm => hm.1.1)
  have hsncJ : ∀ R ∈ V, IsSncAt (pullback X π₀) R → (1 : K) ∈ starIdeal V (pullback X π₀) η w N₀ R := by
    intro R hR hsnc
    by_cases hRη : R ≤ η
    · exfalso
      have htop := (hL.snc K X π₀ V hG hτ R hR).1 hsnc
      letI : Fintype (components V (pullback X π₀) R) := (hL.fin K X π₀ V hG hτ R hR).fintype
      have hsubη : components V (pullback X π₀) η ⊆ components V (pullback X π₀) R :=
        fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
      obtain ⟨ξ₀, hξ₀⟩ :=
        Set.nonempty_of_ncard_ne_zero (by omega : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.components V (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π₀) η).ncard ≠ 0)
      have hint := exists_int_weightedSum_eq_of_mem_closure (extendWeightByZero (W := V) (R := R) w)
        (tropicalization V (pullback X π₀) R '' boundaryMonoid (pullback X π₀) R)
        (fun s hs => by
          obtain ⟨m, hm, rfl⟩ := hs
          obtain ⟨z, hz⟩ := hwz m (mem_boundaryMonoid_of_le hI hG hR hη hRη hm)
          exact ⟨z, by rw [← hz, weightedOrderSum_eq_sum_extendWeightByZero (W := V) (R := R) hsubη]; rfl⟩)
        (Pi.single ⟨ξ₀, hsubη hξ₀⟩ 1) (by
          show Pi.single _ 1 ∈ monomialLattice V (pullback X π₀) R
          rw [htop]; trivial)
      obtain ⟨z, hz⟩ := hint
      rw [Finset.sum_eq_single (⟨ξ₀, hsubη hξ₀⟩ : components V (pullback X π₀) R)
        (fun j _ hj => by simp [hj]) (by simp)] at hz
      have e : extendWeightByZero (W := V) (R := R) w ⟨ξ₀, hsubη hξ₀⟩ = w ⟨ξ₀, hξ₀⟩ := by simp [extendWeightByZero, hξ₀]
      simp only [Pi.single_eq_same, Int.cast_one, mul_one, e] at hz
      have a1 : (0 : ℚ) < z := hz ▸ hw0 _
      have a2 : (z : ℚ) < 1 := hz ▸ hw1 _
      have b1 : 0 < z := by exact_mod_cast a1
      have b2 : z < 1 := by exact_mod_cast a2
      omega
    · rw [hunit R hR hRη]
      exact Submodule.subset_span rfl
  have hGN : IsGoodLogSetting X π₀ (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) :=
    hL.isGoodLogSetting_normalizedBlowup K X π₀ V _ hG hτ hJ hJm
      (fun R hR => (em (IsSncAt (pullback X π₀) R)).elim (fun hs => Or.inl (hsncJ R hR hs))
        (fun hs => Or.inr ((hG.2.2.2.2.2.2 R hR).resolve_right hs)))
  have hnotin : ∀ R ∈ V, R ≤ η → R ∉ normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀) := by
    intro R hR hRη hRn
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ξ', c, -, hξ'V, hcomps, -⟩ :=
      hJd R hR hRη R hRn (VarietyProperties.dominates_refl R)
    have : ξ' ∈ components (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R := by
      rw [hcomps]; exact Set.mem_insert _ _
    rw [← components_eq_of_mem_of_mem hB hG.2.2.1 hGN.2.2.1 hR hRn] at this
    exact hξ'V this.1
  have hnew : ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀), R' ∉ V →
      (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').FiniteIndex ∧
      (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').index < maxMultiplicity V (pullback X π₀) := by
    intro R' hR' hR'V
    obtain ⟨R, hR, j, -, -, A, -, -, hd⟩ := id hR'
    by_cases hRη : R ≤ η
    · obtain ⟨-, hmono, ρ, -, hRρ, -, -, -, hnot, ξ', c, hc, -, hcomps, hord⟩ :=
        hJd R hR hRη R' hR' hd
      have key := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.MonomialLatticeIndex.index_monomialLattice_lt_of_dominates hB hI hL hS hG hGN hτ w hw0 hw1 hR hRη (hSimp R hR) hR' hd hmono hRρ
        hnot hc hcomps hord
      obtain ⟨ηR, hηR, -, -, hdvd⟩ := exists_mem_strata_le_components_eq_index_dvd hL hI hG hτ hR
      refine ⟨key.1, lt_of_lt_of_le key.2 ?_⟩
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (AddSubgroup.finiteIndex_iff.1 (hSimp ηR hηR.1))) hdvd).trans (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.MonomialLatticeIndex.index_monomialLattice_le_maxMultiplicity hL hG hτ hηR)
    · exfalso; apply hR'V
      obtain ⟨s, hs, -, hsp⟩ := (hN.at_pt hG.2.2.1 hJ hR (hunit R hR hRη)).1 ⟨hR', hd.1⟩
      rw [Set.mem_singleton_iff] at hs
      rw [hs, normalizedBlowupChart_singleton_one hB (isChartPoint_of_mem hG.2.2.1 hR)] at hsp
      exact ((VarietyProperties.mem_spec_iff hB hG.2.2.1 hR).1 hsp).1
  have hold : ∀ R' ∈ V, R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀) →
      (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').index =
        (monomialLattice V (pullback X π₀) R').index ∧
      ((monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').FiniteIndex ↔
        (monomialLattice V (pullback X π₀) R').FiniteIndex) := by
    intro R' hV hn
    rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
    have := orderLattice_index_congr (pullback X π₀) _ _
      (components_eq_of_mem_of_mem (π := pullback X π₀) hB hG.2.2.1 hGN.2.2.1 hV hn) (boundaryMonoid (pullback X π₀) R')
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨starIdeal V (pullback X π₀) η w N₀, hJ, hJm, hGN, ?_, ?_, ?_⟩
  · intro R' hR'
    by_cases hR'V : R' ∈ V
    · exact (hold R' hR'V hR').2.2 (hSimp R' hR'V)
    · exact (hnew R' hR' hR'V).1
  · have hle : maxMultiplicity (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) ≤ maxMultiplicity V (pullback X π₀) := by
      apply csSup_le'
      rintro _ ⟨R', hR's, rfl⟩
      by_cases hR'V : R' ∈ V
      · show (monomialLattice _ _ R').index ≤ _
        rw [(hold R' hR'V hR's.1).1]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.MonomialLatticeIndex.index_monomialLattice_le_maxMultiplicity hL hG hτ ⟨hR'V, hR's.2⟩
      · exact (hnew R' hR's.1 hR'V).2.le
    unfold multiplicityMeasure
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le hle with hlt | heq
    · left; exact hlt
    · right
      refine ⟨heq, ?_⟩
      have hsub : strata (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) ∩
          {R | (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R).index =
            maxMultiplicity (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀)} ⊆
          strata V (pullback X π₀) ∩ {R | (monomialLattice V (pullback X π₀) R).index = maxMultiplicity V (pullback X π₀)} := by
        rintro R' ⟨hR's, hidx⟩
        by_cases hR'V : R' ∈ V
        · refine ⟨⟨hR'V, hR's.2⟩, ?_⟩
          show (monomialLattice V (pullback X π₀) R').index = maxMultiplicity V (pullback X π₀)
          rw [← (hold R' hR'V hR's.1).1, ← heq]; exact hidx
        · exfalso
          have := (hnew R' hR's.1 hR'V).2
          rw [show (monomialLattice (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) R').index =
            maxMultiplicity (normalizedBlowup V (starIdeal V (pullback X π₀) η w N₀)) (pullback X π₀) from hidx, heq] at this
          exact lt_irrefl _ this
      apply Set.ncard_lt_ncard _ ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.MonomialLatticeIndex.strata_finite hL hG hτ).inter_of_left _)
      rw [Set.ssubset_iff_of_subset hsub]
      exact ⟨R₀, ⟨hR₀s, hR₀m⟩, fun h => hnotin R₀ hR₀s.1 hR₀η h.1.1⟩
  · exact hsncJ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization
