import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform.PrincipalHull
import Desingularization.WeakFactorization.LogChartChanges.AfterCoordinateBlowup
import Desingularization.WeakFactorization.LogChartChanges.PermissibleBlowupSnc
import Desingularization.WeakFactorization.MonomialTowers.LogMonomialPersistence
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.MonomialHullPresentation
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.IntrinsicResidualExponents
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

private theorem least_of_eq_at {π II π' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hπ : π' R = π R) (hI : II' R = II R) (hH : monomialHull π' II' R = monomialHull π II R)
    (h : ∀ P : LogMonomialPresentation π II R, ∃ b ∈ residualExponents P, ∀ b' ∈ residualExponents P, b ≤ b') :
    ∀ P : LogMonomialPresentation π' II' R, ∃ b ∈ residualExponents P, ∀ b' ∈ residualExponents P, b ≤ b' := by
  intro P
  let Q : LogMonomialPresentation π II R :=
    { coordinates := { P.coordinates with bdry := by rw [← hπ]; exact P.coordinates.bdry }
      snc := P.snc
      coefficient' := P.coefficient'
      unit := P.unit
      unit_injective := P.unit_injective
      initialSize := P.initialSize
      size := P.size
      presentation_eq := by rw [← hI]; exact P.presentation_eq
      nondegenerate := P.nondegenerate }
  have key : residualExponents Q = residualExponents P := by
    unfold residualExponents hullIndices
    rw [hH]
    rfl
  obtain ⟨b, hb, hmin⟩ := h Q
  rw [← key]
  exact ⟨b, hb, hmin⟩

private theorem orderAtLeast_of_eq_at {π II π' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (hπ : π' R = π R) (hI : II' R = II R) (hH : monomialHull π' II' R = monomialHull π II R) {n : ℕ}
    (h : OrderAtLeast π II R n) : OrderAtLeast π' II' R n := by
  intro P
  let Q : LogMonomialPresentation π II R :=
    { coordinates := { P.coordinates with bdry := by rw [← hπ]; exact P.coordinates.bdry }
      snc := P.snc
      coefficient' := P.coefficient'
      unit := P.unit
      unit_injective := P.unit_injective
      initialSize := P.initialSize
      size := P.size
      presentation_eq := by rw [← hI]; exact P.presentation_eq
      nondegenerate := P.nondegenerate }
  have hQ := h Q
  rw [hH]
  exact hQ

theorem least_residual_exponent_off_center {X : _root_.Desingularization.LogRegularModels.Model k K} {π C II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hC : IsPermissibleCenter X π C)
    (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ C R)
    (h : ∀ P : LogMonomialPresentation π II R, ∃ b ∈ residualExponents P, ∀ b' ∈ residualExponents P, b ≤ b') :
    ∀ P : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) R, ∃ b ∈ residualExponents P, ∀ b' ∈ residualExponents P, b ≤ b' := by
  intro P
  exact least_of_eq_at (boundary_pullback_away_from_center hX hC hR h1) (ideal_pullback_self hX hII hR)
    (monomialHull_blowup_away hX hC hII hR h1) h P

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem hypotheses_preserved_by_blowup_of (hMH : MonomialHullEq k) (hNI : ResidualExponentsIntrinsic k) (hP : PermissibleBlowup k) (hCC : CoordinateChart' k)
    (hL : LogMonomialPersists k) : HypothesesPreservedByBlowup k := by
  intro K _ _ X π II C ρ₀ h3 hG
  obtain ⟨⟨hS, hII, hLM, hPr, hOrd⟩, -, hLe⟩ := id h3
  obtain ⟨hPC, -, hAdm⟩ := id hG
  obtain ⟨hS', hfix⟩ := hP K X π C hS hPC
  have hover : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver
      (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) X := by
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hd⟩ := hR'
    exact ⟨R, hR, hd⟩
  have hcoh : _root_.Desingularization.LogRegularModels.IsCoherentIdeal
      (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X II) :=
    ToricResolution.ImageLattices.isIdealSheaf_pullback (ChartProperties.idealSheafAxioms k) hS.is_variety
      hS'.is_variety hover hII
  have hLM' := hL K X π C II hS hPC hII hLM (by
    intro R hR h1
    obtain ⟨P⟩ := hLM R hR
    obtain ⟨i, hi⟩ := ((hAdm R hR h1).2 P).1
    refine ⟨P, {i}, (Set.toFinite (hullIndices P)).toFinset, ?_⟩
    rw [hi, Set.Finite.coe_toFinset, Finset.coe_singleton, Set.image_singleton, Set.insert_eq])
  have key : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C,
      IsPrincipalAt (monomialHull (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C))
          (_root_.Desingularization.LogRegularModels.pullback X II)) R' ∧
        (_root_.Desingularization.LogRegularModels.pullback X II R' ≠
            monomialHull (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C))
              (_root_.Desingularization.LogRegularModels.pullback X II) R' →
          OrderAtLeast (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C))
            (_root_.Desingularization.LogRegularModels.pullback X II) R' ρ₀) ∧
        (InNonMonomialLocus (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C))
            (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ R' →
          ∀ P' : LogMonomialPresentation (_root_.Desingularization.LogRegularModels.pullback X (mulIdeal π C))
              (_root_.Desingularization.LogRegularModels.pullback X II) R',
            ∃ b ∈ residualExponents P', ∀ b' ∈ residualExponents P', b ≤ b') := by
    intro R' hR'
    obtain ⟨R, hR, hd⟩ := hover R' hR'
    by_cases h1 : (1 : K) ∈ C R
    · have hRR : R' = R := (hfix R hR h1).2 R' hR' hd
      subst hRR
      have hπ := boundary_pullback_away_from_center hS hPC hR h1
      have hI := ideal_pullback_self hS hII hR
      have hH := monomialHull_blowup_away hS hPC hII hR h1
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨g, hg⟩ := hPr R' hR
        exact ⟨g, hH.trans hg⟩
      · intro hne
        rw [hI, hH] at hne
        exact orderAtLeast_of_eq_at hπ hI hH (hOrd R' hR hne)
      · intro hNM
        have hNM' : InNonMonomialLocus π II ρ₀ R' := by
          refine ⟨?_, fun ho => hNM.2 (orderAtLeast_of_eq_at hπ hI hH ho)⟩
          rw [← hI, ← hH]
          exact hNM.1
        exact least_residual_exponent_off_center hS hPC hII hR h1 (hLe R' hR hNM')
    · exact hull_principal_over_center hMH hNI hP hCC h3 hG hR h1 hR' hd
  refine ⟨⟨hS', hcoh, hLM', fun R' hR' => (key R' hR').1, fun R' hR' => (key R' hR').2.1⟩, ?_,
    fun R' hR' hNM => (key R' hR').2.2 hNM⟩
  intro R' hR' hNM P'
  obtain ⟨b, hb, -⟩ := (key R' hR').2.2 hNM P'
  exact ⟨b, hb⟩

theorem hypotheses_preserved_by_blowup : HypothesesPreservedByBlowup k := by
  exact hypotheses_preserved_by_blowup_of k TowerComposition.monomialHull_eq_span_presentation
    residual_exponents_intrinsic (LogChartChanges.snc_normalizedBlowup_of_permissible k)
    (LogChartChanges.exists_log_coordinates_after_coordinate_blowup k)
    (logMonomial_persists_of_charts k (LogChartChanges.exists_log_coordinates_after_coordinate_blowup k)
      (LogChartChanges.snc_normalizedBlowup_of_permissible k))

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform
