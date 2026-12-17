import Desingularization.LogResolution.StableChartRefinement.PointCompAutomorphism
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_adjoinTuple_of_mem_firstChartRingAdjoin (X : ChartTower p K a FF ℓA) : ∀ z ∈ firstChartRingAdjoin X, z ∈ adjoinTuple K a := fun z hz =>
  (sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing X.C₁ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinTuple i)) : firstChartRingAdjoin X ≤ (adjoinTuple K a).toSubalgebra) hz

theorem norm_pointCompAutomorphism (Y : PushedValuation X) (hIso : AutomorphismPreservesGaussNorm Y) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (z : firstChartRingAdjoin X) : ‖pointCompAutomorphism X t S hS π z‖ = ‖Qa ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩‖ := by
  obtain ⟨q, hq, hz⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin X.C₁ a z.2
  have e : (⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ : adjoinTuple K a) = evalTupleHom le_sup_left apply_mem_adjoinTuple q :=
    Subtype.ext (by rw [coe_evalTupleHom, ← hz])
  rw [e, hQa, pointCompAutomorphism_apply]
  exact hIso t S hS π hπ q hq _ (by show (FF t).g z = _; rw [hz])

theorem exists_algHom_extends_pointCompAutomorphism (Y : PushedValuation X) (hIso : AutomorphismPreservesGaussNorm Y) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q) :
    ∃ σ₁ : adjoinTuple K a →ₐ[k] Ω, (∀ z : firstChartRingAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ = pointCompAutomorphism X t S hS π z) ∧
      ∀ x, ‖σ₁ x‖ = ‖Qa x‖ := by
  have hρ : ∀ z : firstChartRingAdjoin X, pointCompAutomorphism X t S hS π z = 0 → z = 0 := by
    intro z h
    have h1 := norm_pointCompAutomorphism Y hIso t S hS π hπ Qa hQa z
    rw [h, norm_zero, eq_comm, norm_eq_zero] at h1
    have h2 := (map_eq_zero_iff Qa (RingHom.injective (Qa : adjoinTuple K a →+* Ω))).1 h1
    exact Subtype.ext (by simpa using congrArg Subtype.val h2)
  obtain ⟨σ₁, hσ₁⟩ := exists_algHom_extend_of_injective (mem_adjoinTuple_of_mem_firstChartRingAdjoin X) (exists_eq_div_of_mem_firstChartRingAdjoin X) (pointCompAutomorphism X t S hS π) hρ
  refine ⟨σ₁, hσ₁, fun x => ?_⟩
  obtain ⟨y, hy, z, hz, hz0, hx⟩ := exists_eq_div_of_mem_firstChartRingAdjoin X x x.2
  have e : x = (⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ : adjoinTuple K a) / ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hz⟩ :=
    Subtype.ext (by rw [hx]; rfl)
  rw [e, map_div₀, map_div₀, norm_div, norm_div]
  have h1 := hσ₁ ⟨y, hy⟩
  have h2 := hσ₁ ⟨z, hz⟩
  rw [h1, h2, norm_pointCompAutomorphism Y hIso t S hS π hπ Qa hQa, norm_pointCompAutomorphism Y hIso t S hS π hπ Qa hQa]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
