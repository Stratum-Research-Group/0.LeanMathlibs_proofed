import Desingularization.WeakFactorization.Principalization.IntrinsicExponents.Spans
import Desingularization.SemistableReduction.SncBlowups.ResidueImageLocal
import Desingularization.SemistableReduction.SncBlowups.CutOutByBoundary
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
namespace Desingularization.WeakFactorization.Principalization.IntrinsicExponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem card_add_eq_of_face_spanIn_eq {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P P' : LogMonomialPresentation π II R) (B : Finset (Fin P.coordinates.c)) (B' : Finset (Fin P'.coordinates.c))
    (h : _root_.Desingularization.LogRegularModels.spanIn R (Set.range (fun i => ((P.coordinates.e i : Kˣ) : K)) ∪ P.coordinates.y '' (B : Set (Fin P.coordinates.c))) =
      _root_.Desingularization.LogRegularModels.spanIn R (Set.range (fun i => ((P'.coordinates.e i : Kˣ) : K)) ∪ P'.coordinates.y '' (B' : Set (Fin P'.coordinates.c)))) :
    P.coordinates.r + B.card = P'.coordinates.r + B'.card := by
  obtain ⟨-, hEFT⟩ := isPoint_of_mem_snc_model hX hR
  have hS := snc_log_coord_properties (k := k)
  have hsp : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k :=
    Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨ξ, hξ, hcl, -, -, htr⟩ := hS.face P.coordinates hEFT P.snc Finset.univ B
  obtain ⟨ξ', hξ', hcl', -, -, htr'⟩ := hS.face P'.coordinates hEFT P'.snc Finset.univ B'
  rw [Finset.coe_univ, Set.image_univ] at hcl hcl'
  have hξξ : ξ = ξ' :=
    Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut.eq_of_closureIdeal_eq hξ hξ'
      (by rw [hcl, hcl', h])
  subst hξξ
  obtain ⟨K₂, i1, i2, ρ, hρ⟩ :=
    Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.exists_isResidueMap hsp
      (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isLocalSubalgebra_of_isEssentiallyFiniteType hsp
        (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_spec hsp hEFT hξ))
  have e1 := htr K₂ ρ hρ
  have e2 := htr' K₂ ρ hρ
  have hdim := P.coordinates.dim
  have ht : Algebra.trdeg k K₂ < Cardinal.aleph0 := by
    have hle : Algebra.trdeg k K₂ ≤ Algebra.trdeg k K := by rw [e1]; exact le_add_self
    rw [hdim] at hle
    exact lt_of_le_of_lt hle (Cardinal.natCast_lt_aleph0)
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 ht
  rw [hm] at e1 e2
  have he := e1.symm.trans e2
  norm_cast at he
  simp only [Finset.card_univ, Fintype.card_fin] at he
  omega

theorem card_active_eq {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R : Subalgebra k K} (hR : R ∈ X)
    (P P' : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) (hne : II R ≠ monomialHull π II R) :
    Nat.card (hullIndices P) = Nat.card (hullIndices P') := by
  classical
  have hsets : ∀ Q : LogMonomialPresentation π II R,
      (fun j => Q.coordinates.y (Q.unit j)) '' hullIndices Q =
        Q.coordinates.y '' (((Finset.univ.filter (fun j => j ∈ hullIndices Q)).image Q.unit : Finset (Fin Q.coordinates.c)) : Set (Fin Q.coordinates.c)) := by
    intro Q
    ext x
    simp only [Set.mem_image, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Q.unit j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j, hj, rfl⟩
  have hcard : ∀ Q : LogMonomialPresentation π II R,
      ((Finset.univ.filter (fun j => j ∈ hullIndices Q)).image Q.unit).card = Nat.card (hullIndices Q) := by
    intro Q
    rw [Finset.card_image_of_injective _ Q.unit_injective, Nat.card_eq_card_toFinset]
    congr 1
    ext j
    simp
  have hc := card_add_eq_of_face_spanIn_eq hX hR P P'
    ((Finset.univ.filter (fun j => j ∈ hullIndices P)).image P.unit)
    ((Finset.univ.filter (fun j => j ∈ hullIndices P')).image P'.unit) (by
      have hce := Set.Subset.antisymm (centerSpan_subset hX hR P P' hM hne) (centerSpan_subset hX hR P' P hM hne)
      unfold centerSpan at hce
      rw [hsets P, hsets P'] at hce
      exact hce)
  have hr := card_add_eq_of_face_spanIn_eq hX hR P P' ∅ ∅ (by
      have hee := Set.Subset.antisymm (exponentGeneratorSpan_subset hX hR P P') (exponentGeneratorSpan_subset hX hR P' P)
      unfold exponentGeneratorSpan at hee
      simpa using hee)
  rw [hcard P, hcard P'] at hc
  simp only [Finset.card_empty, add_zero] at hr
  omega

end
end Desingularization.WeakFactorization.Principalization.IntrinsicExponents
