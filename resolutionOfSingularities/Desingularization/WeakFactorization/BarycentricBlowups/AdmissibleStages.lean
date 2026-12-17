import Desingularization.WeakFactorization.BarycentricBlowups.StarPoints
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BarycentricBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

def CreatedStrataBlowup (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
  (V : _root_.Desingularization.LogRegularModels.Model k K) (η : Subalgebra k K), Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V → (∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) → η ∈ V →
  Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η → 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard →
  ∀ ρ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η), ∀ R ∈ V, R ≤ η → _root_.Desingularization.LogRegularModels.Dominates ρ R → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ →
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) R ∧
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ∪ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ ∩ V) ∧
    ∀ ρ' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η), _root_.Desingularization.LogRegularModels.Dominates ρ' R → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ' →
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ' = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ → ρ' = ρ

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def originalComponents (X : _root_.Desingularization.LogRegularModels.Model k K) (π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Set (Subalgebra k K) := {ξ | ξ ∈ X ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X π₀) ξ}

def StageInvariant (X : _root_.Desingularization.LogRegularModels.Model k K) (π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (V : _root_.Desingularization.LogRegularModels.Model k K) : Prop :=
  ∀ ρ ∈ V, ∀ ρ' ∈ V, Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ' →
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ' → (∃ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ, ζ ∉ originalComponents X π₀) → ρ = ρ'

structure IsAdmissibleStage (X : _root_.Desingularization.LogRegularModels.Model k K) (π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (V : _root_.Desingularization.LogRegularModels.Model k K) : Prop where
  good_set : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V
  snc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R
  original : originalComponents X π₀ ⊆ V
  invariant : StageInvariant X π₀ V

def badStrata (X : _root_.Desingularization.LogRegularModels.Model k K) (π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (V : _root_.Desingularization.LogRegularModels.Model k K) : Set (Subalgebra k K) :=
  {η | η ∈ V ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ⊆ originalComponents X π₀ ∧ 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard}

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k) {K : Type u} [Field K] [Algebra k K]
include F

theorem new_point {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hsnc : ∀ R ∈ V, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback X π₀) R) {η : Subalgebra k K} (hηV : η ∈ V) (hη : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (_root_.Desingularization.LogRegularModels.pullback X π₀) η)
    (h2 : 2 ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {R' : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    R' ∉ V ∧ ∃ ξ' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) R', ξ' ∉ V := by
  obtain ⟨hGB, hst⟩ := star_points F hG hsnc hηV hη h2
  obtain ⟨ρ, -, -, -, -, -, -, ξ', c, -, hξ'V, hcomp, -⟩ := hst R hR hRη R' hR' hd
  have hξ' : ξ' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) R' := by
    rw [hcomp]; exact Set.mem_insert _ _
  refine ⟨fun hR'V => hξ'V ?_, ξ', hξ', hξ'V⟩
  obtain ⟨hξ'B, hR'ξ', -⟩ := hξ'
  obtain ⟨-, -, hV, -, -⟩ := hG
  obtain ⟨-, -, hVB, -, -⟩ := hGB
  exact mem_of_le_of_mem F hV hVB hR'V hR' hξ'B hR'ξ'

theorem exists_step (hNS : CreatedStrataBlowup k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π₀ : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {V : _root_.Desingularization.LogRegularModels.Model k K} (hSt : IsAdmissibleStage X π₀ V)
    {η : Subalgebra k K} (hηB : η ∈ badStrata X π₀ V)
    (hmax : ∀ R ∈ V, (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R ∩ originalComponents X π₀).ncard ≤ (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η).ncard) :
    Desingularization.WeakFactorization.ToroidalFans.CoordinateCenter k V (_root_.Desingularization.LogRegularModels.pullback X π₀) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) ∧ Desingularization.WeakFactorization.IsRegularCenter V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η) ∧
      IsAdmissibleStage X π₀ (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) ∧ badStrata X π₀ (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) ⊆ badStrata X π₀ V \ {η} := by
  obtain ⟨hG, hsnc, hor, hinv⟩ := hSt
  obtain ⟨hηV, hη, hηo, h2⟩ := hηB
  have hV := hG
  obtain ⟨-, -, hV, -, -⟩ := hV
  obtain ⟨hGB, -⟩ := star_points F hG hsnc hηV hη h2
  have hVB := hGB
  obtain ⟨-, -, hVB, -, -⟩ := hVB
  have hJ := closureIdeal_isIdeal F hV hηV h2
  have hold : ∀ {θ : Subalgebra k K}, θ ∈ V → ¬θ ≤ η → θ ∈ (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) := fun hθ hle =>
    PrincipalMonomialIdeals.mem_normalizedBlowup_of_one_mem (ChartProperties.normalizedBlowupChartDescription k) hV hJ hθ
      (one_mem_closureIdeal_of_not_le F hle)
  have hcompeq : ∀ {θ : Subalgebra k K}, θ ∈ V → θ ∈ (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) → Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) θ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) θ :=
    fun h1 h2 => OrderLattices.components_eq_of_mem_of_mem F.subalgebra_spectrum hVB hV h2 h1
  have hnew : ∀ {θ R : Subalgebra k K}, θ ∈ (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) → R ∈ V → R ≤ η → _root_.Desingularization.LogRegularModels.Dominates θ R →
      ∃ ξ' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) θ, ξ' ∉ V :=
    fun hθ hR hRη hd => (new_point F hG hsnc hηV hη h2 hR hRη hθ hd).2
  refine ⟨closure_coordinates F hG hsnc hηV hη h2, closureIdeal_regular F hG hsnc hηV hη h2, ⟨hGB, ?_, ?_, ?_⟩, ?_⟩
  · intro R'' hR''
    rcases normalizedBlowup_point_cases F hV hηV h2 hR'' with ⟨hR''V, -⟩ | ⟨R, hR, hRη, hd⟩
    · exact hsnc R'' hR''V
    · exact snc_after_blowup F hG hsnc hηV hη h2 hR hRη hR'' hd
  · intro ξ hξ
    have hξV := hor hξ
    obtain ⟨-, hξb⟩ := hξ
    refine hold hξV fun hle => ?_
    have hξc := components_of_component F hG hsnc hξV hξb
    have hsub : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ⊆ {ξ} := by
      intro ζ hζ
      rw [← hξc]
      obtain ⟨h1, h2', h3⟩ := hζ
      exact (show ζ ∈ V ∧ ξ ≤ ζ ∧ _ from ⟨h1, le_trans hle h2', h3⟩)
    have hc := Set.ncard_le_ncard hsub (Set.finite_singleton ξ)
    rw [Set.ncard_singleton] at hc
    omega
  · intro ρ hρ ρ' hρ' hs hs' heq hex
    obtain ⟨ζ, hζ, hζo⟩ := hex
    rcases normalizedBlowup_point_cases F hV hηV h2 hρ with ⟨hρV, -⟩ | ⟨R, hR, hRη, hd⟩ <;>
      rcases normalizedBlowup_point_cases F hV hηV h2 hρ' with ⟨hρ'V, -⟩ | ⟨R', hR', hR'η, hd'⟩
    · rw [hcompeq hρV hρ, hcompeq hρ'V hρ'] at heq
      rw [hcompeq hρV hρ] at hζ
      exact hinv ρ hρV ρ' hρ'V hs hs' heq ⟨ζ, hζ, hζo⟩
    · obtain ⟨ξ', hξ', hξ'V⟩ := hnew hρ' hR' hR'η hd'
      rw [← heq, hcompeq hρV hρ] at hξ'
      obtain ⟨hx, -⟩ := hξ'
      exact absurd hx hξ'V
    · obtain ⟨ξ', hξ', hξ'V⟩ := hnew hρ hR hRη hd
      rw [heq, hcompeq hρ'V hρ'] at hξ'
      obtain ⟨hx, -⟩ := hξ'
      exact absurd hx hξ'V
    · obtain ⟨hRs, hRc, huniq⟩ := hNS K X π₀ V η hG hsnc hηV hη h2 ρ hρ R hR hRη hd hs
      obtain ⟨hR's, hR'c, -⟩ := hNS K X π₀ V η hG hsnc hηV hη h2 ρ' hρ' R' hR' hR'η hd' hs'
      rw [← heq] at hR'c
      have hRR' : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R' := hRc.trans hR'c.symm
      have hReq : R = R' := by
        by_cases hS : ∃ z ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components (_root_.Desingularization.LogRegularModels.normalizedBlowup V (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal η)) (_root_.Desingularization.LogRegularModels.pullback X π₀) ρ ∩ V, z ∉ originalComponents X π₀
        · obtain ⟨z, hz, hzo⟩ := hS
          exact hinv R hR R' hR' hRs hR's hRR' ⟨z, by rw [hRc]; exact Or.inr hz, hzo⟩
        · push Not at hS
          have hRo : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R ⊆ originalComponents X π₀ := by
            intro x hx
            rw [hRc] at hx
            rcases hx with hx | hx
            · exact hηo hx
            · exact hS x hx
          have hfin := components_finite k F.subalgebra_spectrum F.coherent_ideals F.normal_variety F.krull K X π₀ V hG R hR
          have hsub : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) η ⊆ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (_root_.Desingularization.LogRegularModels.pullback X π₀) R := by
            rw [hRc]; exact fun x hx => Or.inl hx
          have hle := hmax R hR
          rw [Set.inter_eq_left.mpr hRo] at hle
          have hηR := Set.eq_of_subset_of_ncard_le hsub hle hfin
          have e1 := stratumPoint_eq_of_components_eq k F.subalgebra_spectrum F.normal_variety F.coherent_ideals
            (LogCharts.LogChartProperties.existsLogChartNearPoint k) (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
            (LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k)
            (LogCharts.LogChartProperties.monoidMonomialsAreMonomial k)
            (LogCharts.LogChartProperties.noFreeParametersOnStratum k) F.krull
            (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k) K X π₀ V hG
          have e2 : R = η := e1 R hR R hR η hηV le_rfl hRη hRs hη hηR.symm
          have e3 : R' = η := e1 R' hR' R' hR' η hηV le_rfl hR'η hR's hη (hRR'.symm.trans hηR.symm)
          rw [e2, e3]
      subst hReq
      exact (huniq ρ' hρ' hd' hs' heq.symm).symm
  · intro θ hθ
    obtain ⟨hθB, hθs, hθo, hθ2⟩ := hθ
    rcases normalizedBlowup_point_cases F hV hηV h2 hθB with ⟨hθV, hθη⟩ | ⟨R, hR, hRη, hd⟩
    · rw [hcompeq hθV hθB] at hθo hθ2
      refine ⟨?_, fun h => hθη (le_of_eq (Set.mem_singleton_iff.mp h))⟩
      exact (show θ ∈ V ∧ _ ∧ _ ∧ _ from ⟨hθV, hθs, hθo, hθ2⟩)
    · obtain ⟨ξ', hξ', hξ'V⟩ := hnew hθB hR hRη hd
      exact absurd (hor (show ξ' ∈ originalComponents X π₀ from hθo hξ')) hξ'V

end
end Desingularization.WeakFactorization.BarycentricBlowups
