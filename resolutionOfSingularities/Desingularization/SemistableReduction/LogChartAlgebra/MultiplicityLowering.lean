import Desingularization.SemistableReduction.LogChartAlgebra.FractionalWeightsOfNonSnc
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem normalize_eq_self_of_isPoint (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hP : IsPoint R) : Desingularization.LogRegularModels.normalization R = R := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    exact (hB.pt hP).2.1 x hx
  · intro x hx
    apply Algebra.subset_adjoin
    show IsIntegral R x
    have : x = algebraMap R K ⟨x, hx⟩ := rfl
    rw [this]; exact isIntegral_algebraMap

theorem normalizedBlowupChart_one_one (hB : SubalgebraSpectrumProperties k) {R : Subalgebra k K} (hP : IsPoint R) : normalizedBlowupChart R {1} 1 = R := by
  unfold normalizedBlowupChart
  have : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / 1) '' ({1} : Set K)) = R := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      apply Set.union_subset subset_rfl
      simp [R.one_mem]
    · intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
  rw [this, normalize_eq_self_of_isPoint hB hP]

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {1} := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    exact Submodule.mem_span_singleton.2 ⟨⟨s, hS hs⟩, by simp [Algebra.smul_def]⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span h1

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices

namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices
universe u

theorem starSubdivisionLowersMultiplicity (k : Type u) [Field k] (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hL : LocalToricStructure k)
    (hD : StarSubdivisionCharts k) (hE : Desingularization.CommutativeAlgebraAndCones.RationalCones.ExistsNonzeroBoxPoint) (hS : Desingularization.CommutativeAlgebraAndCones.RationalCones.StarSubdivisionIndexLt) : StarSubdivisionLowersMultiplicity k := by
  intro K _ _ X π₀ V hG hSimp hns
  classical
  obtain ⟨R₀, hR₀s, hR₀m, hR₀ne⟩ := exists_stratum_maxMultiplicity_ne_top_of_not_snc hI hL hG hSimp hns
  obtain ⟨η, hη, hR₀η, hst, w, hw0, hw1, hwz, h2⟩ := exists_stratum_fractional_weights_of_ne_top hI hL hE hG hR₀s.1 (hSimp R₀ hR₀s.1) hR₀ne
  obtain ⟨N₀, hN₀, hall⟩ := hD K X π₀ V hG η hη hst w hw0 hwz h2
  obtain ⟨hJ, hJm, hJd⟩ := hall N₀ hN₀ dvd_rfl
  have hGN : IsGoodModelOver X π₀ (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) := hL.isGoodModelOver_normalizedBlowup K X π₀ V _ hG hJ hJm
  have hnotin : ∀ R ∈ V, R ≤ η → R ∉ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀) := by
    intro R hR hRη hRn
    obtain ⟨-, -, ρ, -, -, -, -, -, -, ξ', c, -, hξ'V, hcomps, -⟩ := hJd R hR hRη R hRn (NormalVarietyProperties.dominates_refl R)
    have : ξ' ∈ components (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) R := by rw [hcomps]; exact Set.mem_insert _ _
    rw [← components_eq_of_mem_of_mem hB hG.2.2.1 hGN.2.2.1 hR hRn] at this
    exact hξ'V this.1
  have hunit : ∀ R ∈ V, ¬ R ≤ η → starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀ R = Desingularization.LogRegularModels.spanIn R {1} := by
    intro R hR h
    exact spanIn_eq_spanIn_one_of_one_mem ⟨one_mem_mono hI hG hR, fun h' => absurd h' h⟩ (fun m hm => hm.1.1)
  have hnew : ∀ R' ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀), R' ∉ V →
      (monomialLattice (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) R').FiniteIndex ∧
      (monomialLattice (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) R').index < maxMultiplicity V (Desingularization.LogRegularModels.pullback X π₀) := by
    intro R' hR' hR'V
    obtain ⟨R, hR, j, -, -, A, -, -, hd⟩ := id hR'
    by_cases hRη : R ≤ η
    · obtain ⟨-, hmono, ρ, -, hRρ, -, -, -, hnot, ξ', c, hc, -, hcomps, hord⟩ := hJd R hR hRη R' hR' hd
      have key := monomialLattice_index_lt_of_star_blowup_point hB hI hL hS hG hGN w hw0 hw1 hR hRη (hSimp R hR) hR' hd hmono hRρ hnot hc hcomps hord
      obtain ⟨ηR, hηR, -, -, hdvd⟩ := exists_stratum_le_components_eq_index_dvd hL hI hG hR
      refine ⟨key.1, lt_of_lt_of_le key.2 ?_⟩
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.finiteIndex_iff.1 (hSimp ηR hηR.1))) hdvd).trans
        (index_monomialLattice_le_maxMultiplicity hL hG hηR)
    · exfalso; apply hR'V
      obtain ⟨s, hs, -, hsp⟩ := (hN.at_pt hG.2.2.1 hJ hR (hunit R hR hRη)).1 ⟨hR', hd.1⟩
      rw [Set.mem_singleton_iff] at hs
      rw [hs, normalizedBlowupChart_one_one hB (isPoint_of_mem hG.2.2.1 hR)] at hsp
      exact ((NormalVarietyProperties.mem_spec_iff_mem_variety_and_le hB hG.2.2.1 hR).1 hsp).1
  have hold : ∀ R' ∈ V, R' ∈ Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀) →
      (monomialLattice (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) R').index = (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R').index ∧
      ((monomialLattice (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) R').FiniteIndex ↔
        (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R').FiniteIndex) := by
    intro R' hV hn
    rw [monomialLattice_eq_orderLattice, monomialLattice_eq_orderLattice]
    have := orderLattice_index_congr (Desingularization.LogRegularModels.pullback X π₀) _ _ (components_eq_of_mem_of_mem (π := Desingularization.LogRegularModels.pullback X π₀) hB hG.2.2.1 hGN.2.2.1 hV hn) (Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R')
    exact ⟨this.1.symm, this.2.symm⟩
  refine ⟨starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀, hJ, hJm, hGN, ?_, ?_, ?_⟩
  · intro R' hR'
    by_cases hR'V : R' ∈ V
    · exact (hold R' hR'V hR').2.2 (hSimp R' hR'V)
    · exact (hnew R' hR' hR'V).1
  · have hle : maxMultiplicity (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) ≤ maxMultiplicity V (Desingularization.LogRegularModels.pullback X π₀) := by
      apply csSup_le'
      rintro _ ⟨R', hR's, rfl⟩
      by_cases hR'V : R' ∈ V
      · show (monomialLattice _ _ R').index ≤ _
        rw [(hold R' hR'V hR's.1).1]; exact index_monomialLattice_le_maxMultiplicity hL hG ⟨hR'V, hR's.2⟩
      · exact (hnew R' hR's.1 hR'V).2.le
    unfold multiplicityMeasure
    rw [Prod.Lex.toLex_lt_toLex]
    rcases lt_or_eq_of_le hle with hlt | heq
    · left; exact hlt
    · right
      refine ⟨heq, ?_⟩
      have hsub : strata (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) ∩
          {R | (monomialLattice (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) R).index =
            maxMultiplicity (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀)} ⊆
          strata V (Desingularization.LogRegularModels.pullback X π₀) ∩ {R | (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R).index = maxMultiplicity V (Desingularization.LogRegularModels.pullback X π₀)} := by
        rintro R' ⟨hR's, hidx⟩
        by_cases hR'V : R' ∈ V
        · refine ⟨⟨hR'V, hR's.2⟩, ?_⟩
          show (monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R').index = maxMultiplicity V (Desingularization.LogRegularModels.pullback X π₀)
          rw [← (hold R' hR'V hR's.1).1, ← heq]; exact hidx
        · exfalso
          have := (hnew R' hR's.1 hR'V).2
          rw [show (monomialLattice (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) R').index =
            maxMultiplicity (Desingularization.LogRegularModels.normalizedBlowup V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N₀)) (Desingularization.LogRegularModels.pullback X π₀) from hidx, heq] at this
          exact lt_irrefl _ this
      apply Set.ncard_lt_ncard _ ((strata_finite hL hG).inter_of_left _)
      rw [Set.ssubset_iff_of_subset hsub]
      exact ⟨R₀, ⟨hR₀s, hR₀m⟩, fun h => hnotin R₀ hR₀s.1 hR₀η h.1.1⟩
  · intro R hR hsnc
    by_cases hRη : R ≤ η
    · exfalso
      have htop := (hL.snc K X π₀ V hG R hR).1 hsnc
      letI : Fintype (components V (Desingularization.LogRegularModels.pullback X π₀) R) := (hL.fin K X π₀ V hG R hR).fintype
      have hsubη : components V (Desingularization.LogRegularModels.pullback X π₀) η ⊆ components V (Desingularization.LogRegularModels.pullback X π₀) R := fun ξ h => ⟨h.1, hRη.trans h.2.1, h.2.2⟩
      obtain ⟨ξ₀, hξ₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard ≠ 0)
      have hint := forall_mem_closure_weightedSum_int (extendWeightsByZero (W := V) (R := R) w) (tropicalization V (Desingularization.LogRegularModels.pullback X π₀) R '' Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R)
        (fun s hs => by
          obtain ⟨m, hm, rfl⟩ := hs
          obtain ⟨z, hz⟩ := hwz m (mem_mono_of_le hI hG hR hη hRη hm)
          exact ⟨z, by rw [← hz, weightedOrderSum_eq_sum_extendWeightsByZero (W := V) (R := R) hsubη]; rfl⟩)
        (Pi.single ⟨ξ₀, hsubη hξ₀⟩ 1) (by
          show Pi.single _ 1 ∈ monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) R
          rw [htop]; trivial)
      obtain ⟨z, hz⟩ := hint
      rw [Finset.sum_eq_single (⟨ξ₀, hsubη hξ₀⟩ : components V (Desingularization.LogRegularModels.pullback X π₀) R)
        (fun j _ hj => by simp [hj]) (by simp)] at hz
      have e : extendWeightsByZero (W := V) (R := R) w ⟨ξ₀, hsubη hξ₀⟩ = w ⟨ξ₀, hξ₀⟩ := by simp [extendWeightsByZero, hξ₀]
      simp only [Pi.single_eq_same, Int.cast_one, mul_one, e] at hz
      have a1 : (0 : ℚ) < z := hz ▸ hw0 _
      have a2 : (z : ℚ) < 1 := hz ▸ hw1 _
      have b1 : 0 < z := by exact_mod_cast a1
      have b2 : z < 1 := by exact_mod_cast a2
      omega
    · rw [hunit R hR hRη]
      exact Submodule.subset_span rfl

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution
