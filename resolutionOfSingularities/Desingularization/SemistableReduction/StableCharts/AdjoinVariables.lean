import Desingularization.SemistableReduction.StableCharts.UnitBallDynamics
import Desingularization.SemistableReduction.ChartsOfValuations.LocalizationAtCenter
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem range_variables (Z : LaterGaussExtension Y) : Set.range (parameterAndGaussVariables Z) = insert Y.u (Set.range Z.b) := by
  simp [parameterAndGaussVariables, Fin.range_cons]

theorem adjoinTuple_gaussVariables_eq_sup_adjoin_variables (Z : LaterGaussExtension Y) :
    adjoinTuple (adjoinTuple K ![Y.u]) Z.b = K ⊔ IntermediateField.adjoin k ((Finset.univ.image (parameterAndGaussVariables Z) : Finset Ω) : Set Ω) := by
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, range_variables, Set.insert_eq,
    IntermediateField.adjoin_union, ← sup_assoc]
  simp [adjoinTuple, Matrix.range_cons, Matrix.range_empty]

theorem normValuation_parameter (Y : PushedValuation X) : normValuation Ω Y.u = Y.ru := by
  have h := Y.gauss.1 (Fin.castAdd _ 0)
  simpa using h

theorem normValuation_variables_lt_one (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : normValuation Ω (parameterAndGaussVariables Z i) < 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [parameterAndGaussVariables, Fin.cons_zero]; rw [normValuation_parameter]; exact_mod_cast Y.ru_lt
  · simp only [parameterAndGaussVariables, Fin.cons_succ]; rw [Z.gauss.1 j]; exact_mod_cast (Z.r_mem j).2

noncomputable abbrev adjoinVars (Z : LaterGaussExtension Y) : Subalgebra k Ω := Z.A₁ ⊔ Algebra.adjoin k (Set.range (parameterAndGaussVariables Z))

theorem isAffineModel_adjoinVars (hB : LargeField k Ω) (Z : LaterGaussExtension Y) :
    IsAffineModel (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (adjoinVars Z) ∧ (X.C₁.R : Set Ω) ⊆ localizationSetAtCenter (normValuation Ω) (adjoinVars Z) ∧
      ∀ i, parameterAndGaussVariables Z i ∈ adjoinVars Z := by
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    ext; simpa using hB.triv c hc
  have hs : ((Finset.univ.image (parameterAndGaussVariables Z) : Finset Ω) : Set Ω) = Set.range (parameterAndGaussVariables Z) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨?_, ?_, fun i => (le_sup_right : Algebra.adjoin k _ ≤ adjoinVars Z) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  · have h := Z.hA₁.1.sup_adjoin hw (Finset.univ.image (parameterAndGaussVariables Z)) (fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact (normValuation_variables_lt_one Z i).le)
    rw [← adjoinTuple_gaussVariables_eq_sup_adjoin_variables, hs] at h
    exact h
  · rw [Z.hA₁.2]
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    exact ⟨g, (le_sup_left : Z.A₁ ≤ adjoinVars Z) hg, h, (le_sup_left : Z.A₁ ≤ adjoinVars Z) hh, h1, rfl⟩

end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
