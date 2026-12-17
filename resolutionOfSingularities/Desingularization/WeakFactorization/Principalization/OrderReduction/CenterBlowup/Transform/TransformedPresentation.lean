import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform.GoodCenterFacts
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

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def transformedPresentation {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (P : LogMonomialPresentation π II R) (D' II' : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' (D' R')) (hsnc : SncCoordinates Cd') (G : Fin P.coefficient' → K) (t : Fin P.coefficient' → Fin Cd'.c)
    (ht : Function.Injective t) (hy : ∀ j, P.coordinates.y (P.unit j) = G j * Cd'.y (t j))
    (he : ∀ a, _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' (monomial P.coordinates a)) (hG : ∀ j a, _root_.Desingularization.WeakFactorization.MonomialTowers.IsUnitTimesMonomial Cd' (monomial P.coordinates a * G j))
    (heq : II' R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomial P.coordinates '' P.initialSize ∪ ⋃ j, (fun a => monomial P.coordinates a * P.coordinates.y (P.unit j)) '' P.size j)) :
    LogMonomialPresentation D' II' R' where
  coordinates := Cd'
  snc := hsnc
  coefficient' := P.coefficient'
  unit := t
  unit_injective := ht
  initialSize := (fun a => exponentOf Cd' (monomial P.coordinates a)) '' P.initialSize
  size := fun j => (fun a => exponentOf Cd' (monomial P.coordinates a * G j)) '' P.size j
  presentation_eq := by
    rw [heq]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_unit_mul
      rintro x (⟨a, ha, rfl⟩ | hx)
      · obtain ⟨w, hw, e⟩ := exponentOf_spec Cd' (he a)
        exact ⟨w, _, hw, Or.inl ⟨_, ⟨a, ha, rfl⟩, rfl⟩, e⟩
      · obtain ⟨j, a, ha, rfl⟩ := Set.mem_iUnion.1 hx
        obtain ⟨w, hw, e⟩ := exponentOf_spec Cd' (hG j a)
        refine ⟨w, monomial Cd' (exponentOf Cd' (monomial P.coordinates a * G j)) * Cd'.y (t j), hw,
          Or.inr (Set.mem_iUnion.2 ⟨j, _, ⟨a, ha, rfl⟩, rfl⟩), ?_⟩
        show monomial P.coordinates a * P.coordinates.y (P.unit j) = w * (monomial Cd' (exponentOf Cd' (monomial P.coordinates a * G j)) * Cd'.y (t j))
        rw [hy j]
        linear_combination Cd'.y (t j) * e
    · apply spanIn_subset_of_unit_mul
      rintro x (⟨_, ⟨a, ha, rfl⟩, rfl⟩ | hx)
      · obtain ⟨w, hw, e⟩ := monomial_exponentOf Cd' (he a)
        exact ⟨w, _, hw, Or.inl ⟨a, ha, rfl⟩, e⟩
      · obtain ⟨j, _, ⟨a, ha, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hx
        obtain ⟨w, hw, e⟩ := monomial_exponentOf Cd' (hG j a)
        refine ⟨w, monomial P.coordinates a * P.coordinates.y (P.unit j), hw, Or.inr (Set.mem_iUnion.2 ⟨j, a, ha, rfl⟩), ?_⟩
        show monomial Cd' (exponentOf Cd' (monomial P.coordinates a * G j)) * Cd'.y (t j) = w * (monomial P.coordinates a * P.coordinates.y (P.unit j))
        rw [hy j]
        linear_combination Cd'.y (t j) * e
  nondegenerate := by
    obtain ⟨a, ha | ha⟩ := P.nondegenerate
    · exact ⟨_, Or.inl ⟨a, ha, rfl⟩⟩
    · obtain ⟨j, ha⟩ := Set.mem_iUnion.1 ha
      exact ⟨_, Or.inr (Set.mem_iUnion.2 ⟨j, a, ha, rfl⟩)⟩

theorem spanIn_monomials_eq_least {R : Subalgebra k K} {πR : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (hC : SncCoordinates C) {S : Set (Fin C.r → ℕ)}
    {b0 : Fin C.r → ℕ} (h0 : b0 ∈ S) (hmin : ∀ b ∈ S, b0 ≤ b) :
    _root_.Desingularization.LogRegularModels.spanIn R (monomial C '' S) = _root_.Desingularization.LogRegularModels.spanIn R {monomial C b0} := by
  have he : ∀ i, (C.e i : K) ∈ R := by
    intro i
    have hmem : (C.e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]
      refine Submodule.subset_span (Or.inl ⟨Pi.single i (1 : ℤ), (hC _).2 ?_, ?_, ?_⟩)
      · intro j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      · simp
      · rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
    exact hmem.1
  have hmono : ∀ b, monomial C b ∈ R := fun b =>
    Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (he i) _)
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨monomial C (b - b0), hmono _⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    simp only [monomial, ← Finset.prod_mul_distrib, ← pow_add]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Pi.sub_apply, Nat.sub_add_cancel (hmin b hb i)]
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨b0, h0, rfl⟩)

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Transform
