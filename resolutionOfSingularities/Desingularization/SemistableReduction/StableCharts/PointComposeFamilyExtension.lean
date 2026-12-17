import Desingularization.SemistableReduction.StableCharts.ChartAdjoin
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem mem_adjoinTuple_of_mem_chartAdjoin (X : ChartTowerData p K a FF ℓA) : ∀ z ∈ chartAdjoin X, z ∈ adjoinTuple K a := fun z hz =>
  (sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_localRing X.C₁ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple i)) : chartAdjoin X ≤ (adjoinTuple K a).toSubalgebra) hz

theorem norm_pointComposeFamily (Y : PushedEmbedding X) (hIso : IsIsometricOnAdjoin Y) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleInto le_sup_left mem_adjoinTuple q) = eval₂ (restrictQ Y : K →+* Ω) a q)
    (z : chartAdjoin X) : ‖pointComposeFamily X t S hS π z‖ = ‖Qa ⟨z, mem_adjoinTuple_of_mem_chartAdjoin X z z.2⟩‖ := by
  obtain ⟨q, hq, hz⟩ := exists_mvPolynomial_eval₂_of_mem_sup_adjoin X.C₁ a z.2
  have e : (⟨z, mem_adjoinTuple_of_mem_chartAdjoin X z z.2⟩ : adjoinTuple K a) = evalTupleInto le_sup_left mem_adjoinTuple q :=
    Subtype.ext (by rw [coe_evalTupleInto, ← hz])
  rw [e, hQa, pointComposeFamily_apply]
  exact hIso t S hS π hπ q hq _ (by show (FF t).g z = _; rw [hz])

theorem exists_algHom_extending_pointComposeFamily (Y : PushedEmbedding X) (hIso : IsIsometricOnAdjoin Y) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleInto le_sup_left mem_adjoinTuple q) = eval₂ (restrictQ Y : K →+* Ω) a q) :
    ∃ σ₁ : adjoinTuple K a →ₐ[k] Ω, (∀ z : chartAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_chartAdjoin X z z.2⟩ = pointComposeFamily X t S hS π z) ∧
      ∀ x, ‖σ₁ x‖ = ‖Qa x‖ := by
  have hρ : ∀ z : chartAdjoin X, pointComposeFamily X t S hS π z = 0 → z = 0 := by
    intro z h
    have h1 := norm_pointComposeFamily Y hIso t S hS π hπ Qa hQa z
    rw [h, norm_zero, eq_comm, norm_eq_zero] at h1
    have h2 := (map_eq_zero_iff Qa (RingHom.injective (Qa : adjoinTuple K a →+* Ω))).1 h1
    exact Subtype.ext (by simpa using congrArg Subtype.val h2)
  obtain ⟨σ₁, hσ₁⟩ := exists_extension_of_forall_eq_div (mem_adjoinTuple_of_mem_chartAdjoin X) (exists_eq_div_of_mem_adjoinTuple X) (pointComposeFamily X t S hS π) hρ
  refine ⟨σ₁, hσ₁, fun x => ?_⟩
  obtain ⟨y, hy, z, hz, hz0, hx⟩ := exists_eq_div_of_mem_adjoinTuple X x x.2
  have e : x = (⟨y, mem_adjoinTuple_of_mem_chartAdjoin X y hy⟩ : adjoinTuple K a) / ⟨z, mem_adjoinTuple_of_mem_chartAdjoin X z hz⟩ :=
    Subtype.ext (by rw [hx]; rfl)
  rw [e, map_div₀, map_div₀, norm_div, norm_div]
  have h1 := hσ₁ ⟨y, hy⟩
  have h2 := hσ₁ ⟨z, hz⟩
  rw [h1, h2, norm_pointComposeFamily Y hIso t S hS π hπ Qa hQa, norm_pointComposeFamily Y hIso t S hS π hπ Qa hQa]

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
