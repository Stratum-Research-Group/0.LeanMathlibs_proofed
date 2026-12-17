import Desingularization.LogResolution.StableChartRefinement.DynamicsLevelSets
import Desingularization.LogResolution.ValuationCharts.Monomials
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem normValuation_apply (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem norm_tuple_apply_eq_one (Y : PushedValuationWithFamilies X) (i : Fin N) : ‖a i‖ = 1 := by
  have h := Y.gauss₁.1 (Fin.castAdd _ i)
  rw [normValuation_apply, Fin.append_left] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := by
  intro c hc
  rw [normValuation_apply]
  ext
  simpa using hB.triv c hc

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (hB : IsLargeHahnField k Ω) (Y : PushedValuationWithFamilies X) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (f : Ω) (hf : f ∈ centerSubalgebraSupAdjoin C a) : ‖f‖ ≤ 1 := by
  have h := centerSubalgebra_le_one (sup_adjoin_le_one (normValuation_algebraMap_eq_one hB) (fun g hg => C.valuation_le_one hg)
    (s := Set.range a) (by rintro _ ⟨i, rfl⟩; rw [normValuation_apply]; exact_mod_cast (norm_tuple_apply_eq_one Y i).le)) f hf
  rw [normValuation_apply] at h
  exact_mod_cast h

theorem isCentredPoint_comp_of_isometry (hB : IsLargeHahnField k Ω) (Y : PushedValuationWithFamilies X) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) :
    IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin C a).val) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hj]
    exact ⟨norm_le_one_of_mem_centerSubalgebraAdjoin hB Y C f f.2, id⟩
  · simp [hj, hf]

theorem centerSubalgebraAdjoin_firstChart_le_secondChart : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := by
  have h2 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h3 : X.C₁.R ⊔ Algebra.adjoin k (Set.range a) ≤ X.C₂.R ⊔ Algebra.adjoin k (Set.range a) :=
    sup_le_sup_right h2 _
  exact centerSubalgebra_mono h3

theorem algHom_eq_comp_inclusion {A B : Subalgebra k Ω} (h : A ≤ B) (π : A →ₐ[k] Ω) (j : Ω →ₐ[k] Ω)
    (h1 : ∀ f : A, π f = j f) : π = (j.comp B.val).comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun f => h1 f

theorem mem_levelSet_six_of_isConjugateOfIdentity (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (P : Point Z) (hP : IsConjugateOfIdentity Z P) : P ∈ levelSet Z 6 := by
  obtain ⟨j, hj, -, h1, h2⟩ := hP
  refine ⟨?_, fun i => by rw [h2, hj]⟩
  rw [algHom_eq_comp_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) h1]
  exact X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart _ (isCentredPoint_comp_of_isometry hB Y X.C₂ j hj)

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
