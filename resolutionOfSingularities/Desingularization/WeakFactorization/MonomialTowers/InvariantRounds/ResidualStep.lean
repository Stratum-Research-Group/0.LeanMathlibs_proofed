import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ActiveCardinality
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

private theorem residualStep_spanIn_subset {K : Type u} [Field K] [Algebra k K] {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R' S := by
  intro x hx
  unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
  simp only [SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy => exact Submodule.smul_mem (Submodule.span (↥R') S) (⟨(r : K), h r.2⟩ : R') hy

private theorem residualStep_spanIn_spanIn {K : Type u} [Field K] [Algebra k K] {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R S) = _root_.Desingularization.LogRegularModels.spanIn R' S := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    exact Submodule.span_le.mpr (residualStep_spanIn_subset k h S) hx
  · intro x hx
    unfold _root_.Desingularization.LogRegularModels.spanIn at hx ⊢
    exact Submodule.span_mono (Submodule.subset_span : S ⊆ ↑(Submodule.span (↥R) S)) hx

private theorem residualStep_le_of_dominates {K : Type u} [Field K] [Algebra k K] {R R' : Subalgebra k K} (h : _root_.Desingularization.LogRegularModels.Dominates R' R) : R ≤ R' := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at h
  exact h.1

theorem residual_step : ResidualSpansUnderBlowup k := by
  unfold ResidualSpansUnderBlowup
  intro K _ _ X π II C ρ₀ hin hC _hO hB
  have hP : PermissibleBlowup k := Desingularization.WeakFactorization.LogChartChanges.snc_normalizedBlowup_of_permissible k
  have hL : LogMonomialPersists k := logMonomial_persists_of_charts k
    (Desingularization.WeakFactorization.LogChartChanges.exists_log_coordinates_after_coordinate_blowup k) hP
  have hint : ResidualExponentsIntrinsic k := residual_exponents_intrinsic
  obtain ⟨hX, hII, hLM, hPr, hOrd⟩ := id hin
  have hRI : RoundInput (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ := by
    refine roundInput_blowup hP hL hin hC ?_ ?_
    · intro R hR h1
      obtain ⟨P⟩ := hLM R hR
      obtain ⟨i, i', -, hCR⟩ := hB R hR h1 P.coordinates P.snc
      refine ⟨P, {i, i'}, ∅, ?_⟩
      rw [hCR]
      congr 1
      ext x
      simp [Set.image_insert_eq]
    · intro R' hR' R hR h1 hd
      obtain ⟨P⟩ := hLM R hR
      obtain ⟨P', ι, htot, hn0, hn⟩ := exists_transformed_presentation hX hC hR hR' hd (hB R hR h1) P
      obtain ⟨hhull, hIIe, hmap⟩ := transform_over_center hX hC hR hR' hd P P' ι htot hn0 hn
      have hpr' : IsPrincipalAt (monomialHull (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II)) R' := by
        obtain ⟨g, hg⟩ := hPr R hR
        unfold IsPrincipalAt
        exact ⟨g, by rw [hhull, hg, residualStep_spanIn_spanIn k (residualStep_le_of_dominates k hd)]⟩
      refine ⟨hpr', fun hne => ?_⟩
      have hneR : II R ≠ monomialHull π II R := fun heq => hne (by rw [hIIe, hhull, heq])
      have hoR := rhoGe_iff_card_active.1 (hOrd R hR hneR)
      have hsnc' : SncSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) := (hP K X π C hX hC).1
      rw [rhoGe_iff_card_active]
      intro P''
      rw [(hint K (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' P'' P' hsnc' hR' hpr' hne).1]
      exact le_trans (hoR P) (card_active_le_of_map P P' ι hmap)
  refine ⟨hRI, ?_⟩
  obtain ⟨hsnc', -, -, hPr', -⟩ := id hRI
  intro R' hR' hloc
  rcases mem_blowup_cases hP hX hC hR' with ⟨hR'X, h1⟩ | ⟨R, hR, h1, hd⟩
  · have hlocR := (inNonMonomialLocus_blowup_away_iff hX hC hII hR'X h1).1 hloc
    refine ⟨R', hR'X, TowerComposition.dominates_refl R', hlocR, ?_⟩
    intro P1 P2
    have hb := boundary_pullback_away_from_center hX hC hR'X h1
    have hi := ideal_pullback_self hX hII hR'X
    have hQ := (hint K X π II R' (LogMonomialPresentation.castIdeal hi (LogMonomialPresentation.castBoundary hb P1)) P2
      hX hR'X (hPr R' hR'X) hlocR.1).2
    rw [← hQ, residualExponents_castIdeal, residualExponents_castBoundary]
    rfl
  · obtain ⟨hne', hnot'⟩ := hloc
    have hsmall : ∀ Q : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R', Nat.card (hullIndices Q) ≤ ρ₀ := by
      intro Q
      by_contra hlt
      rw [not_le] at hlt
      apply hnot'
      rw [rhoGe_iff_card_active]
      intro P''
      rw [(hint K (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' P'' Q hsnc' hR' (hPr' R' hR') hne').1]
      omega
    obtain ⟨P⟩ := hLM R hR
    obtain ⟨P', ι, htot, hn0, hn⟩ := exists_transformed_presentation hX hC hR hR' hd (hB R hR h1) P
    obtain ⟨hhull, hIIe, hmap⟩ := transform_over_center hX hC hR hR' hd P P' ι htot hn0 hn
    have hneR : II R ≠ monomialHull π II R := fun heq => hne' (by rw [hIIe, hhull, heq])
    have hnotR : ¬ OrderAtLeast π II R (ρ₀ + 1) := by
      rw [rhoGe_iff_card_active]
      intro hall
      have h1' := hall P
      have h2' := card_active_le_of_map P P' ι hmap
      have h3' := hsmall P'
      omega
    refine ⟨R, hR, hd, ⟨hneR, hnotR⟩, ?_⟩
    intro P1 P2
    obtain ⟨Q, ιQ, htotQ, hn0Q, hnQ⟩ := exists_transformed_presentation hX hC hR hR' hd (hB R hR h1) P2
    obtain ⟨-, -, hmapQ⟩ := transform_over_center hX hC hR hR' hd P2 Q ιQ htotQ hn0Q hnQ
    have hP2 : ρ₀ ≤ Nat.card (hullIndices P2) := rhoGe_iff_card_active.1 (hOrd R hR hneR) P2
    have hA := active_iff_of_map P2 Q ιQ hmapQ (le_trans (hsmall Q) hP2)
    rw [(hint K (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R' P1 Q hsnc' hR' (hPr' R' hR') hne').2, residualExponents_transform P2 Q ιQ hn0Q hnQ hA,
      spanIn_exponentTransform P2.coordinates Q.coordinates htotQ]

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
