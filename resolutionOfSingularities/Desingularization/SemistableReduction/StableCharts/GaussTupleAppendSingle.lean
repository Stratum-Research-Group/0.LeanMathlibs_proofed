import Desingularization.SemistableReduction.StableCharts.TorusStability
import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter
import Desingularization.SemistableReduction.StableCharts.AppendSingleIndependence
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace FlowStabilizationCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_single (u₀ : Ω) : Set.range ![u₀] = {u₀} := by ext; simp [eq_comm]

theorem isGaussTuple_append_single {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    {M : IntermediateField k Ω} (hMa : adjoinTuple (adjoinTuple K₀ T) a ≤ M) {u₀ : Ω} {r₀ : ℝ≥0}
    (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀]) {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) ((M ⊔ k⟮u₀⟯) ⊔ adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) a).val u c) :
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![u₀] u) (Fin.append ![r₀] c) := by
  rw [sup_eq_left.2 hMa]
  refine ProductChartPushforward.isGaussTuple_append hGu (MonomialElements.isGaussTuple_of_le ?_ hG)
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  rw [range_single]
  exact le_sup_right.trans le_sup_left

theorem sup_adjoin_append_single (A : Subalgebra k Ω) (u₀ : Ω) {s : ℕ} (u : Fin s → Ω) :
    (A ⊔ Algebra.adjoin k {u₀}) ⊔ Algebra.adjoin k (Set.range u) =
      A ⊔ Algebra.adjoin k (Set.range (Fin.append ![u₀] u)) := by
  rw [range_append, range_single, Algebra.adjoin_union, sup_assoc]

theorem adjoinTuple_sup_adjoin_singleton (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    adjoinTuple K₀ T ⊔ IntermediateField.adjoin k ((({u₀} : Finset Ω)) : Set Ω) = adjoinTuple K₀ (Fin.append T ![u₀]) := by
  rw [← adjoinTuple_adjoinTuple, adjoinTuple_single]
  simp

theorem hasMonomialDenominatorsOver_localSubalgebra_append (hCtr : LocalizationAtCenterSupAdjoinEq (k := k) (Ω := Ω)) (hB : LargeField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ}
    {T : Fin j → Ω} {u₀ : Ω} {r₀ : ℝ≥0} (hr1 : r₀ < 1) (hu : ‖u₀‖₊ = r₀)
    {F : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) F) {s : ℕ} (u : Fin s → Ω)
    (Ax : FormalFlow (adjoinTuple K₀ T)) (Ax' : FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])))
    (hSg : (Ax'.Sg : Set Ω) = localizationAtCenterSubalgebra (normValuation Ω) (Ax.Sg ⊔ Algebra.adjoin k (Set.range ![u₀])))
    (hD : ∀ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])) B → (Ax'.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin k (Set.range u))) :
    ∀ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) (adjoinTuple K₀ T) B → (Ax.Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B →
      C.HasMonomialDenominatorsOver (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![u₀] u))) := by
  intro B hBa hBs
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := AdjoinCorank.normValuation_algebraMap_eq_one_of_largeField hB
  have hA := Desingularization.SemistableReduction.LocalMonomialization.IsAffineModel.sup_adjoin hw hBa {u₀} (by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    have : ‖z‖₊ ≤ 1 := hu ▸ hr1.le
    simpa [normValuation] using this)
  rw [adjoinTuple_sup_adjoin_singleton] at hA
  rw [← sup_adjoin_append_single]
  refine hD _ (by simpa using hA) ?_
  rw [hSg, hCtr _ _ hBs, range_single]

end FlowStabilizationCorankSucc
end Desingularization.SemistableReduction.FormalFlows
