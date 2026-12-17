import Desingularization.LogResolution.StableChartRefinement.TorusActionStability
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.StableChartRefinement.AlgebraicIndependentAppend
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem range_vec_single (u₀ : Ω) : Set.range ![u₀] = {u₀} := by ext; simp [eq_comm]

theorem isGaussTuple_append_of_isGaussTuple {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω}
    {M : IntermediateField k Ω} (hMa : adjoinTuple (adjoinTuple K₀ T) a ≤ M) {u₀ : Ω} {r₀ : ℝ≥0}
    (hGu : IsGaussTuple (normValuation Ω) M.val ![u₀] ![r₀]) {s : ℕ} {u : Fin s → Ω} {c : Fin s → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) ((M ⊔ k⟮u₀⟯) ⊔ adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) a).val u c) :
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![u₀] u) (Fin.append ![r₀] c) := by
  rw [sup_eq_left.2 hMa]
  refine PushedFamilies.isGaussTuple_append hGu (isGaussTuple_of_le ?_ hG)
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  rw [range_vec_single]
  exact le_sup_right.trans le_sup_left

theorem sup_adjoin_sup_adjoin_eq_append (A : Subalgebra k Ω) (u₀ : Ω) {s : ℕ} (u : Fin s → Ω) :
    (A ⊔ Algebra.adjoin k {u₀}) ⊔ Algebra.adjoin k (Set.range u) =
      A ⊔ Algebra.adjoin k (Set.range (Fin.append ![u₀] u)) := by
  rw [range_fin_append, range_vec_single, Algebra.adjoin_union, sup_assoc]

theorem adjoinTuple_sup_adjoin_eq_append (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (u₀ : Ω) :
    adjoinTuple K₀ T ⊔ IntermediateField.adjoin k ((({u₀} : Finset Ω)) : Set Ω) = adjoinTuple K₀ (Fin.append T ![u₀]) := by
  rw [← adjoinTuple_adjoinTuple_eq_append, adjoinTuple_singleton]
  simp

theorem hasMonomialDenominators_append_of_localSubalgebra_eq (hCtr : CenterSupAdjoinEqCenter (k := k) (Ω := Ω)) (hB : IsLargeHahnField k Ω) {K₀ : IntermediateField k Ω} {j : ℕ}
    {T : Fin j → Ω} {u₀ : Ω} {r₀ : ℝ≥0} (hr1 : r₀ < 1) (hu : ‖u₀‖₊ = r₀)
    {F : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) F) {s : ℕ} (u : Fin s → Ω)
    (Ax : FormalFlow (adjoinTuple K₀ T)) (Ax' : FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])))
    (hSg : (Ax'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Ax.Sg ⊔ Algebra.adjoin k (Set.range ![u₀])))
    (hD : ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ (Fin.append T ![u₀])) B → (Ax'.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u))) :
    ∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → (Ax.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![u₀] u))) := by
  intro B hBa hBs
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := AdjoinedVariable.normValuation_algebraMap_eq_one_of_isLargeHahnField hB
  have hA := Desingularization.LogResolution.LocalMonomialization.IsAffineModel.sup_adjoin hw hBa {u₀} (by
    intro z hz
    rw [Finset.mem_singleton] at hz
    subst hz
    have : ‖z‖₊ ≤ 1 := hu ▸ hr1.le
    simpa [normValuation] using this)
  rw [adjoinTuple_sup_adjoin_eq_append] at hA
  rw [← sup_adjoin_sup_adjoin_eq_append]
  refine hD _ (by simpa using hA) ?_
  rw [hSg, hCtr _ _ hBs, range_vec_single]

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
