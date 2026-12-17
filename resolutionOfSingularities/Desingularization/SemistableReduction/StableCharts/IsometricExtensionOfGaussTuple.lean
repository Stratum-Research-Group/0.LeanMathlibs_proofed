import Desingularization.SemistableReduction.StableCharts.CloseExtensionProperty
import Desingularization.SemistableReduction.StableCharts.AdjoinTupleTranscendenceDegree
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem productChartRing_algHom_ext (X : ChartTowerData p K a FF ℓA) (π π' : productChartRing X.C₁ a →ₐ[k] Ω)
    (h1 : ∀ f (hf : f ∈ X.C₁.R), π ⟨f, firstChart_le_productChartRing X hf⟩ = π' ⟨f, firstChart_le_productChartRing X hf⟩)
    (h2 : ∀ i, π ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ = π' ⟨a i, tuple_mem_productChartRing X.C₁ i⟩) : π = π' := by
  have hS : X.C₁.R ⊔ Algebra.adjoin k (Set.range a) ≤ equalizerSubalgebra π π' := by
    refine sup_le (fun f hf => (mem_equalizerSubalgebra π π').2 ⟨_, h1 f hf⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (mem_equalizerSubalgebra π π').2 ⟨_, h2 i⟩
  refine AlgHom.ext fun z => ?_
  obtain ⟨_, h⟩ := (mem_equalizerSubalgebra π π').1 (mem_equalizerSubalgebra_of_eq_centerSubalgebra π π' rfl hS z z.2)
  exact h

theorem norm_le_one_of_mem_productChartRing (hB : LargeField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L)
    (f : Ω) (hf : f ∈ productChartRing C a) : ‖f‖ ≤ 1 := by
  have h := valuation_le_one_of_mem_localizationAtCenterSubalgebra (valuation_le_one_of_mem_sup_adjoin (normValuation_algebraMap_eq_one hB) (fun g hg => C.valuation_le_one hg)
    (s := Set.range a) (by rintro _ ⟨i, rfl⟩; rw [normValuation_apply]; exact_mod_cast (ha i))) f hf
  rw [normValuation_apply] at h
  exact_mod_cast h

theorem isCentredPoint_of_norm_apply_eq (hB : LargeField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L)
    (π : productChartRing C a →ₐ[k] Ω) (hπ : ∀ f, ‖π f‖ = ‖(f : Ω)‖) : IsCentredPoint (productChartRing C a) C.x π := by
  refine ⟨fun f => ?_, fun i f hf => by rw [hπ, hf]⟩
  rw [hπ]
  exact ⟨norm_le_one_of_mem_productChartRing hB ha C f f.2, id⟩

theorem exists_isometric_algEquiv_extend_of_isGaussTuple (hB : LargeField k Ω) {L : IntermediateField k Ω} (hL : Algebra.trdeg k L < Cardinal.aleph0) (P : L →ₐ[k] Ω)
    (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) {e : ℕ} (z z' : Fin e → Ω) (r : Fin e → ℝ≥0) (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) L.val z r) (hG' : IsGaussTuple (normValuation Ω) P z' r) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, ‖j w‖ = ‖w‖) ∧ (∀ f : L, j f = P f) ∧ ∀ i, j (z i) = z' i := by
  have hM2 : ∀ i, z i ∈ L ⊔ adjoin k (Set.range z) := fun i =>
    (le_sup_right : adjoin k (Set.range z) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨ψ, h1, h2, h3⟩ := Desingularization.SemistableReduction.EquivariantActions.ShiftAction.exists_isometric_extension_of_isGaussTuple (le_sup_left : L ≤ L ⊔ adjoin k (Set.range z)) hM2 le_rfl
    hr hG hP hG'
  have htr := (JacobianBound.trdeg_adjoinTuple_le L z).trans_lt (Cardinal.add_lt_aleph0 hL (Cardinal.natCast_lt_aleph0))
  obtain ⟨j, hj, hjψ⟩ := hB.ext (L ⊔ adjoin k (Set.range z)) htr ψ h3
  refine ⟨j, hj, fun f => ?_, fun i => ?_⟩
  · have := hjψ (IntermediateField.inclusion le_sup_left f)
    rw [h1] at this
    exact this
  · have := hjψ ⟨z i, hM2 i⟩
    rw [h2] at this
    exact this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
