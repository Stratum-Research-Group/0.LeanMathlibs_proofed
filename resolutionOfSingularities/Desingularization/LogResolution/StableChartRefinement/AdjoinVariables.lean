import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem range_variables (Z : GaussExtension Y) : Set.range (allGaussVars Z) = insert Y.u (Set.range Z.b) := by
  simp [allGaussVars, Fin.range_cons]

theorem adjoinTuple_adjoinTuple_eq_sup_adjoin_variables (Z : GaussExtension Y) :
    adjoinTuple (adjoinTuple K ![Y.u]) Z.b = K ⊔ IntermediateField.adjoin k ((Finset.univ.image (allGaussVars Z) : Finset Ω) : Set Ω) := by
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_variables, Set.insert_eq,
    IntermediateField.adjoin_union, ← sup_assoc]
  simp [adjoinTuple, Matrix.range_cons, Matrix.range_empty]

theorem normValuation_gaussVariable (Y : PushedValuationWithFamilies X) : normValuation Ω Y.u = Y.ru := by
  have h := Y.gauss.1 (Fin.castAdd _ 0)
  simpa using h

theorem normValuation_variables_lt_one (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : normValuation Ω (allGaussVars Z i) < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [allGaussVars, Fin.cons_zero]; rw [normValuation_gaussVariable]; exact_mod_cast Y.ru_lt
  · simp only [allGaussVars, Fin.cons_succ]; rw [Z.gauss.1 j]; exact_mod_cast (Z.r_mem j).2

noncomputable abbrev adjoinVars (Z : GaussExtension Y) : Subalgebra k Ω := Z.A₁ ⊔ Algebra.adjoin k (Set.range (allGaussVars Z))

theorem isAffineModel_adjoinVars (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) :
    IsAffineModel κg (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (adjoinVars Z) ∧ (X.C₁.R : Set Ω) ⊆ centerLocalization (normValuation Ω) (adjoinVars Z) ∧
      ∀ i, allGaussVars Z i ∈ adjoinVars Z := by
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    ext; simpa using hB.triv c hc
  have hs : ((Finset.univ.image (allGaussVars Z) : Finset Ω) : Set Ω) = Set.range (allGaussVars Z) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨?_, ?_, fun i => (le_sup_right : Algebra.adjoin k _ ≤ adjoinVars Z) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  · have h := Z.hA₁.1.sup_adjoin hw (Finset.univ.image (allGaussVars Z)) (fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact (normValuation_variables_lt_one Z i).le)
    rw [← adjoinTuple_adjoinTuple_eq_sup_adjoin_variables, hs] at h
    exact h
  · rw [Z.hA₁.2]
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨g, (le_sup_left : Z.A₁ ≤ adjoinVars Z) hg, h, (le_sup_left : Z.A₁ ≤ adjoinVars Z) hh, h1, rfl⟩

end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
