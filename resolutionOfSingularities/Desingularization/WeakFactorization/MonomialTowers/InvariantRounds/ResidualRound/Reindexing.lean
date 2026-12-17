import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound.DicksonLemma
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.InducedPresentations
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.Pullbacks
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
namespace Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem monomial_reindex {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'')
    (σ : Fin P''.coordinates.r → Fin P.coordinates.r) (hσ : Function.Injective σ)
    (he : ∀ i'', ((P''.coordinates.e i'' : Kˣ) : K) = ((P.coordinates.e (σ i'') : Kˣ) : K))
    (heu : ∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((P.coordinates.e i : Kˣ) : K) ↔ ∀ i'', σ i'' ≠ i) (a : Fin P.coordinates.r → ℕ) :
    ∃ w ∈ unitSubgroup R'', monomial P.coordinates a = (w : K) * monomial P''.coordinates (a ∘ σ) := by
  classical
  refine ⟨∏ i ∈ (Finset.univ.image σ)ᶜ, P.coordinates.e i ^ a i, Subgroup.prod_mem _ fun i hi => ?_, ?_⟩
  · apply Subgroup.pow_mem
    have hi' : ∀ i'', σ i'' ≠ i := fun i'' h => by simp [← h] at hi
    obtain ⟨h1, -, h2⟩ := (heu i).2 hi'
    exact ⟨h1, by simpa using h2⟩
  · have e1 : (∏ i'', P''.coordinates.e i'' ^ a (σ i'')) = ∏ i ∈ Finset.univ.image σ, P.coordinates.e i ^ a i := by
      rw [Finset.prod_image (fun x _ y _ h => hσ h)]
      refine Finset.prod_congr rfl fun i'' _ => ?_
      rw [Units.ext (he i'')]
    rw [monomial_eq_prod_units, monomial_eq_prod_units, ← Units.val_mul]
    congr 1
    simp only [Function.comp]
    rw [e1, mul_comm, Finset.prod_mul_prod_compl]

theorem monomial_reindex_mem {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'')
    (σ : Fin P''.coordinates.r → Fin P.coordinates.r) (hσ : Function.Injective σ)
    (he : ∀ i'', ((P''.coordinates.e i'' : Kˣ) : K) = ((P.coordinates.e (σ i'') : Kˣ) : K))
    (heu : ∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((P.coordinates.e i : Kˣ) : K) ↔ ∀ i'', σ i'' ≠ i) (a : Fin P.coordinates.r → ℕ) : monomial P.coordinates a ∈ R'' := by
  obtain ⟨w, hw, e⟩ := monomial_reindex P P'' σ hσ he heu a
  rw [e]
  exact mul_mem hw.1 (monomial_mem P''.coordinates P''.snc _)

theorem span_monomials_reindex {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R'' : Subalgebra k K} (P : LogMonomialPresentation π II R) (P'' : LogMonomialPresentation π II R'')
    (σ : Fin P''.coordinates.r → Fin P.coordinates.r) (hσ : Function.Injective σ)
    (he : ∀ i'', ((P''.coordinates.e i'' : Kˣ) : K) = ((P.coordinates.e (σ i'') : Kˣ) : K))
    (heu : ∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R'' ((P.coordinates.e i : Kˣ) : K) ↔ ∀ i'', σ i'' ≠ i) (T : Set (Fin P.coordinates.r → ℕ)) :
    _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P''.coordinates '' ((fun a => a ∘ σ) '' T)) = _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' T) := by
  rw [Set.image_image]
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw, e⟩ := monomial_reindex P P'' σ hσ he heu a
    have : monomial P''.coordinates (a ∘ σ) = ((w⁻¹ : Kˣ) : K) * monomial P.coordinates a := by
      rw [e, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    show monomial P''.coordinates (a ∘ σ) ∈ _
    rw [this]
    have h1 : monomial P.coordinates a ∈ _root_.Desingularization.LogRegularModels.spanIn R'' (monomial P.coordinates '' T) := subset_span _ ⟨a, ha, rfl⟩
    have := Submodule.smul_mem (Submodule.span R'' (monomial P.coordinates '' T)) (⟨_, hw.2⟩ : R'') h1
    simpa [Subalgebra.smul_def, _root_.Desingularization.LogRegularModels.spanIn] using this
  · apply span_subset_span_of_subset_span
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw, e⟩ := monomial_reindex P P'' σ hσ he heu a
    rw [e]
    have h1 : monomial P''.coordinates (a ∘ σ) ∈ _root_.Desingularization.LogRegularModels.spanIn R'' ((fun a => monomial P''.coordinates (a ∘ σ)) '' T) :=
      subset_span _ ⟨a, ha, rfl⟩
    have := Submodule.smul_mem (Submodule.span R'' _) (⟨_, hw.1⟩ : R'') h1
    simpa [Subalgebra.smul_def, _root_.Desingularization.LogRegularModels.spanIn] using this

end

end Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.ResidualRound
